#!/usr/bin/env bash
# Run one Claude Code experiment inside a bubblewrap sandbox.
#
# Usage: run-sandboxed.sh <experiment-dir> <prompt-file> [--model <model>] [extra claude options]
#   e.g. run-sandboxed.sh ~/AAAI2027-opus-5.5 ~/prompts/aaai2027.tex --model claude-sonnet-5-5 --effort max
#
# --model takes a full model id or an alias (fable, opus, sonnet); the default
# is claude-opus-5-5. Other options, such as --effort, go to claude unchanged.
#
# Inside the sandbox the model sees only: the system (/usr, /etc), the
# experiment directory (read-write), the opam switch and rocq-mcp (read-only),
# and a fresh ~/.claude that belongs to this run. The rest of $HOME is an
# empty tmpfs, /tmp is private, and the network stays on (the API needs it).
#
# Auth: export CLAUDE_CODE_OAUTH_TOKEN (from `claude setup-token`) or
# ANTHROPIC_API_KEY before running; the sandbox cannot see your normal login.
#
# Everything a run produces outside the experiment directory ends up in
# $RUNS/<name>-<model>-<timestamp>-XXXX/: prompt.md, log.jsonl (full stream), claude/
# (transcript, settings, memory). Delete that folder to delete the run.
set -euo pipefail

[[ $# -ge 2 ]] || { sed -n '4,8p' "$0"; exit 2; }
EXP=$(realpath "$1"); PROMPT=$(realpath "$2"); shift 2

MODEL=claude-opus-5-5
EXTRA=()
while [[ $# -gt 0 ]]; do
  case $1 in
    --model) [[ $# -ge 2 ]] || { echo "--model needs a value." >&2; exit 2; }
             MODEL=$2; shift 2 ;;
    --model=*) MODEL=${1#--model=}; shift ;;
    *) EXTRA+=("$1"); shift ;;
  esac
done

# Two runs in one experiment directory would edit each other's files.
exec 9< "$EXP"
flock -n 9 || { echo "Another run is already using $EXP." >&2; exit 1; }
RUNS=${RUNS:-$HOME/claude-runs}
mkdir -p "$RUNS"
RUN=$(mktemp -d "$RUNS/$(basename "$EXP")-${MODEL//\//_}-$(date +%Y%m%d-%H%M%S)-XXXX")
mkdir -p "$RUN/claude"
cp "$PROMPT" "$RUN/prompt.md"
cat > "$RUN/claude/mcp.json" <<EOF
{"mcpServers": {"rocq-mcp": {"type": "stdio", "command": "$HOME/tools/rocq-mcp/launch.sh", "args": []}}}
EOF

AUTH=()
[[ -n ${CLAUDE_CODE_OAUTH_TOKEN:-} ]] && AUTH+=(--setenv CLAUDE_CODE_OAUTH_TOKEN "$CLAUDE_CODE_OAUTH_TOKEN")
[[ -n ${ANTHROPIC_API_KEY:-} ]] && AUTH+=(--setenv ANTHROPIC_API_KEY "$ANTHROPIC_API_KEY")
[[ ${#AUTH[@]} -gt 0 ]] || { echo "Set CLAUDE_CODE_OAUTH_TOKEN or ANTHROPIC_API_KEY first." >&2; exit 2; }

# /etc/resolv.conf is a symlink into /run (systemd-resolved): without its
# target the sandbox has no DNS and every API call fails.
RESOLV=$(dirname "$(readlink -f /etc/resolv.conf)")

SANDBOX=(
  bwrap --unshare-all --share-net --die-with-parent --new-session
  --ro-bind /usr /usr --ro-bind /etc /etc --ro-bind "$RESOLV" "$RESOLV"
  --symlink usr/bin /bin --symlink usr/bin /sbin
  --symlink usr/lib /lib --symlink usr/lib /lib64
  --ro-bind /opt/claude-code /opt/claude-code   # /usr/bin/claude is a wrapper for it
  --ro-bind /home/linuxbrew /home/linuxbrew     # Python used by rocq-mcp's venv
  --proc /proc --dev /dev --tmpfs /tmp
  --tmpfs "$HOME"                               # hide the real home directory
  --ro-bind "$HOME/.opam" "$HOME/.opam"
  --ro-bind "$HOME/tools/rocq-mcp" "$HOME/tools/rocq-mcp"
  --bind "$RUN/claude" "$HOME/.claude"          # per-run Claude Code state
  --bind "$EXP" "$EXP" --chdir "$EXP"
  --clearenv --setenv HOME "$HOME" --setenv USER "$USER"
  --setenv PATH /usr/bin --setenv LANG C.UTF-8 --setenv TERM xterm-256color
  "${AUTH[@]}"
)

echo "run folder: $RUN" >&2
"${SANDBOX[@]}" getent hosts api.anthropic.com > /dev/null \
  || { echo "No DNS inside the sandbox: aborting." >&2; exit 1; }
# The prompt goes in on stdin: a whole paper is too long for one argument.
"${SANDBOX[@]}" claude -p \
  --model "$MODEL" \
  --mcp-config "$HOME/.claude/mcp.json" --strict-mcp-config \
  --tools "Read,Write,Edit,Glob,Grep" \
  --dangerously-skip-permissions \
  --output-format stream-json --verbose \
  "${EXTRA[@]}" < "$RUN/prompt.md" > "$RUN/log.jsonl"
