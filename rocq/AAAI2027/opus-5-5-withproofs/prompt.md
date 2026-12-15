\documentclass[letterpaper]{article} % DO NOT CHANGE THIS
\usepackage{aaai2027}  % DO NOT CHANGE THIS
% The serif, sans-serif, and monospaced fonts are loaded automatically by
% aaai2027.sty (newtxtext, helvet, courier). DO NOT add \usepackage{times},
% \usepackage{helvet}, \usepackage{courier}, or any other font package.
\usepackage[hyphens]{url}  % DO NOT CHANGE THIS
\usepackage{graphicx} % DO NOT CHANGE THIS
\urlstyle{rm} % DO NOT CHANGE THIS
\def\UrlFont{\rm}  % DO NOT CHANGE THIS
\usepackage{natbib}  % DO NOT CHANGE THIS AND DO NOT ADD ANY OPTIONS TO IT
\usepackage{caption} % DO NOT CHANGE THIS AND DO NOT ADD ANY OPTIONS TO IT
\frenchspacing  % DO NOT CHANGE THIS
%
% These are recommended to typeset algorithms but not required. See the subsubsection on algorithms. Remove them if you don't have algorithms in your paper.
% \usepackage{algorithm}
% \usepackage{algorithmic}

%
% These are recommended to typeset listings but not required. See the subsubsection on listing. Remove this block if you don't have listings in your paper.
\usepackage{listings}
\DeclareCaptionStyle{ruled}{labelfont=normalfont,labelsep=colon,strut=off} % DO NOT CHANGE THIS
\lstset{%
  basicstyle={\footnotesize\ttfamily},% footnotesize acceptable for monospace
  numbers=left,numberstyle=\footnotesize,xleftmargin=2em,% show line numbers, remove this entire line if you don't want the numbers.
  aboveskip=0pt,belowskip=0pt,%
  showstringspaces=false,tabsize=2,breaklines=true}
\usepackage{booktabs}

\usepackage{amssymb}% http://ctan.org/pkg/amssymb
\usepackage{pifont}% http://ctan.org/pkg/pifont
\newcommand{\cmark}{\ding{51}}%
\newcommand{\xmark}{\ding{55}}%

\usepackage{amsmath}
\usepackage{amsthm}
\usepackage{stmaryrd}
\usepackage{tikz}
\usepackage{galois}
\usepackage{fontawesome5}

\newtheorem{definition}{Definition}
\newtheorem{theorem}{Theorem}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{example}[theorem]{Example}

\usepackage{mathtools}
\DeclarePairedDelimiter\ceil{\lceil}{\rceil}
\DeclarePairedDelimiter\floor{\lfloor}{\rfloor}
\newcommand\eqdef{\triangleq}
\newcommand\empset{\{\}}
\newcommand{\interpret}[1]{\llbracket #1 \rrbracket}
\newcommand{\sem}[2]{\mathcal{S}^{#1}\interpret{#2}}
\newcommand{\isem}[2]{\mathcal{I}^{#1}\interpret{#2}}
\newcommand{\powerset}{\mathcal{P}}

\newcommand{\llm}{\textcolor{gray}{\raisebox{0.1ex}{\scriptsize\faRobot}}}

\newcounter{rocqcounter}
\newcommand{\autorocq}{\stepcounter{rocqcounter}\texttt{[\llm\,\therocqcounter]}}
\newcommand{\autorocqfake}[1]{\texttt{[\llm\,#1]}}

\newcommand{\tifq}{%
  \begin{tikzpicture}[baseline={(0,0.02)}]
    \draw (0,0) circle (0.03); % bottom circle
    \draw (0,0.05) -- (0,0.1); % vertical line
    \draw (0,0.1) .. controls (0.25,0.22) and (-0.05, 0.4) .. (-0.07,0.15); % upper arc
  \end{tikzpicture}%
}

\newcommand{\tifdotdot}{%
  \begin{tikzpicture}
    \draw (0,0) circle (0.03); % bottom circle
    \draw (0,0.1) circle (0.03); % bottom circle
  \end{tikzpicture}%
}

\newcommand{\tifbar}{%
  \begin{tikzpicture}[baseline={(0,0.07)}]
    \draw (0,0) -- (0,0.35);
    \draw (0.05,0) -- (0.05,0.35);
    \draw (0,0) -- (0.05,0);
    \draw (0,0.35) -- (0.05,0.35);
  \end{tikzpicture}%
}

\newcommand{\tif}[3]{\llparenthesis~ #1 ~\tifq #2 ~\tifdotdot~ #3 ~\rrparenthesis}
\newcommand{\tifbegin}[2]{\llparenthesis~ #1 ~\tifq #2}
\newcommand{\tifcase}[2]{\,\tifbar~ #1 ~\tifq #2}
\newcommand{\tifend}[1]{\,\tifdotdot~ #1 ~\rrparenthesis}


\newcommand{\isbot}[1]{\mathit{isbot}([#1])}
\newcommand{\isbotd}[1]{\mathit{isbot}(#1)}
\newcommand{\isbotx}[1]{\mathit{isbot}_\times(#1)}
\newcommand{\isboti}[1]{\mathit{isbot}_\mathbf{I}(#1)}
\newcommand{\splitjoin}{\mathit{splitjoin}}
\newcommand{\sqcupbot}{\mathbin{\underline{\sqcup}}}

%
% Keep the \pdfinfo as shown here. There's no need
% for you to add the /Title and /Author tags.
\pdfinfo{
/TemplateVersion (2027.1)
}

% DISALLOWED PACKAGES
% \usepackage{authblk} -- This package is specifically forbidden
% \usepackage{balance} -- This package is specifically forbidden
% \usepackage{CJK} -- This package is specifically forbidden
% \usepackage{float} -- This package is specifically forbidden
% \usepackage{flushend} -- This package is specifically forbidden
% \usepackage{fullpage} -- This package is specifically forbidden
% \usepackage{geometry} -- This package is specifically forbidden
% \usepackage{hyperref} -- This package is specifically forbidden
% \usepackage{navigator} -- This package is specifically forbidden
% (or any other package that embeds links such as navigator or hyperref)
% \usepackage{indentfirst} -- This package is specifically forbidden
% \usepackage{layout} -- This package is specifically forbidden
% \usepackage{multicol} -- This package is specifically forbidden
% \usepackage{nameref} -- This package is specifically forbidden
% \usepackage{savetrees} -- This package is specifically forbidden
% \usepackage{setspace} -- This package is specifically forbidden
% \usepackage{stfloats} -- This package is specifically forbidden
% \usepackage{tabu} -- This package is specifically forbidden
% \usepackage{titlesec} -- This package is specifically forbidden
% \usepackage{tocbibind} -- This package is specifically forbidden
% \usepackage{ulem} -- This package is specifically forbidden
% \usepackage{wrapfig} -- This package is specifically forbidden
% DISALLOWED COMMANDS
% \nocopyright -- Your paper will not be published if you use this command
% \addtolength -- This command may not be used
% \balance -- This command may not be used
% \baselinestretch -- Your paper will not be published if you use this command
% \clearpage -- No page breaks of any kind may be used for the final version of your paper
% \columnsep -- This command may not be used
% \newpage -- No page breaks of any kind may be used for the final version of your paper
% \pagebreak -- No page breaks of any kind may be used for the final version of your paper
% \pagestyle -- This command may not be used
% \tiny -- This is not an acceptable font size.
% \vspace{- -- No negative value may be used in proximity of a caption, figure, table, section, subsection, subsubsection, or reference
% \vskip{- -- No negative value may be used to alter spacing above or below a caption, figure, table, section, subsection, subsubsection, or reference

\setcounter{secnumdepth}{1} %May be changed to 1 or 2 if section numbers are desired.

% The file aaai2027.sty is the style file for AAAI Press
% proceedings, working notes, and technical reports.
%

% Title

% Your title must be in mixed case, not sentence case.
% That means all verbs (including short verbs like be, is, using,and go),
% nouns, adverbs, adjectives should be capitalized, including both words in hyphenated terms, while
% articles, conjunctions, and prepositions are lower case unless they
% directly follow a colon or long dash
\title{Autoformalization of Interval Bound Propagation over Integers}
\author{
    %Authors
    % All authors must be in the same font size and format.
    Francesca Guffanti\textsuperscript{\rm 1}\equalcontrib\corresponding,
    Pierre Talbot\textsuperscript{\rm 2}\equalcontrib\corresponding
}

\affiliations{
    %Afiliations
    \textsuperscript{\rm 1}Université Savoie Mont Blanc, France\\
    \textsuperscript{\rm 2}University of Luxembourg, Luxembourg\\
    francesca.guffanti@univ-smb.fr, pierre.talbot@uni.lu
}

\begin{document}

\maketitle

\begin{abstract}
Integer interval arithmetic is a fundamental technique in computer science, and both abstract interpretation and constraint programming rely on it as a lightweight yet effective form of domain propagation.
Surprisingly, propagation for integer-division constraints has never received a complete formal treatment and, to the best of our knowledge, the strongest propagators for such constraints---achieving \textit{bounds(Z) consistency}---have neither been described nor implemented.
An analysis of five widely used constraint systems supports this observation: all five implement division propagators of varying strength, but none achieves bounds(Z) consistency.
We address this gap by defining the strongest bound propagators for four forms of integer division: truncated, floor, ceiling, and Euclidean division.
We formally verify all mathematical claims using an \textit{autoformalization} workflow in which an agentic large language model interacts with the Rocq proof assistant.
The resulting Rocq development provides novel machine-checked proofs of soundness and consistency for addition, subtraction and the four division operations.
We also contribute a new propagator for multiplication built on top of division and proven sound in Rocq.
Analyzing the generated code, we identify several shortcomings of a state-of-the-art LLM agent---most notably that it struggles to reuse abstractions.
To our knowledge, this is the first application of autoformalization to constraint programming, distinct from prior work on verified constraint solving in interactive theorem provers.
\end{abstract}

\section{Introduction}
\label{sec:introduction}

Interval arithmetic is a classical tool in computer science, with applications ranging from numerical analysis to constraint reasoning and static analysis~\cite{moore-interval-1966,cousot-abstract-1977,intervalarithmetic,kulisch-mathematics-2019}.
In constraint programming, integer interval arithmetic has been used since the early development of finite-domain solvers, as it provides a lightweight and efficient form of propagation.
Computing with integer intervals for constraint solving appears at least as early as the ALICE system~\cite{Lauriere197829}.
Since then, interval-based reasoning has remained attractive because it combines low memory cost with effective pruning.

Despite the long history of integer interval reasoning, the literature gives surprisingly little guidance on division propagators\footnote{\textit{Abstract transformer} of a relation in abstract interpretation.}.
Foundational presentations discuss interval reasoning or bounds consistency, but typically focus on addition, subtraction, and sometimes multiplication~\cite{handbook-cp,apt-principles-2003,choi-finite-2006,yuanlin-arc-2000,apt-analysis-2007}.
Early indexical systems in constraint logic programming also support interval-style reasoning through monotonic range expressions, yet they often omit division altogether or restrict it to pointwise forms such as $x/k$ with $k \in \mathbb{Z}\setminus\{0\}$, without defining a general propagator for the division constraint~\cite{codognet-compiling-1996,van-hentenryck-design-1998,entail-fd}.
A related approach is to build integer-division propagators from real divisions followed by rounding~\cite{mine-tutorial-2017}, but it yields imprecise results (Section~\ref{sec:analysis-of-autoformalization}).
To the best of our knowledge, there is no widely adopted formal definition of a sound (i.e.\ does not discard solutions) interval propagator for general integer division in constraint programming.

For generality, we consider four integer division semantics: floor, ceiling, truncated and Euclidean.
The division variants appear in different settings: truncated division is the only one directly standardized in MiniZinc~\cite{nethercote-minizinc:-2007} and XCSP3~\cite{xcsp3-2016}; Euclidean division is used in the SMT-LIB standard~\cite{BarST-SMT-10}; and in abstract interpretation the appropriate operator depends on the target programming language, for instance truncated division for C and Java, floor division for Python, and several variants in Rust.

A year ago, we started to describe interval propagators for those four integer division semantics.
We managed to prove the soundness of the four propagators.
Furthermore, the experiments suggested that those propagators were bounds($\mathbb{Z}$) consistent, that is, the best\footnote{Also called \textit{strongest propagator}.} possible over integer intervals~\cite{choi-finite-2006}.
We could prove soundness because it is compositional, e.g.\ given a propagator $p = p_1 \circ p_2$, proving $p_1$ and $p_2$ sound is sufficient to prove the soundness of their composition.
Unfortunately, the best property is not compositional w.r.t. functional composition; this is a well-known fact in abstract interpretation~\cite{giacobazzi2025best}.
It means the best property must be proven for each execution path, which amounted to dozens of independent execution paths for each propagator.
Even had we written those proofs by hand, it would be hard to verify and trust them.
Ideally, we should have written those proofs in a proof assistant such as Rocq~\cite{rocq}, which guarantees the validity of the proofs.
However, it poses two challenges~\cite{ringer2019qed}: (i) it requires experience and time to write proofs in Rocq, and (ii) each time the definition of the propagator is modified (e.g.\ for optimization purposes), the Rocq proofs must be updated.
For these reasons, the literature on certified constraint solvers is scarce, and only \citet{carlier-2012-fm} have formalized a constraint solving algorithm in Rocq enforcing arc consistency on binary constraint networks.
Another line of research is proof logging, where a (non-certified) solver produces a proof of unsatisfiability or optimality that can be checked by an independent proof checker~\cite{gocht-et-al:LIPIcs.CP.2022.25,flippo-et-al:LIPIcs.CP.2026.24}.
Proof logging and verified constraint solving address the same challenge: making constraint solvers more reliable.
However, proof logging cannot be used to prove that a propagator is the best possible one; it can only be used \textit{a posteriori} to verify the answer of a solver.

A solution to both formalization challenges is proposed by the recent approach of \textit{autoformalization}~\cite{wu2022autoformalization} which leverages a large language model (LLM) to automatically generate formal proofs of informal mathematical statements.
In this paper, we autoformalize 21 mathematical statements in Rocq on general constraint propagation over the Cartesian abstraction (Section~\ref{sec:abstract-satisfaction}) and the interval abstraction with \textit{infinite bounds} (Section~\ref{sec:iad}).
It includes the proofs that the addition, subtraction and four integer-division propagators are the best (Section~\ref{sec:ibp}).
We also propose a new propagator for multiplication defined on top of integer division and show it is strictly stronger than the one of \citet{apt-analysis-2007}.
The analysis of the autoformalization is given in Section~\ref{sec:analysis-of-autoformalization}.

\textbf{Paper as prompt.} The \LaTeX{} source of this paper, without Sections~\ref{sec:analysis-of-autoformalization}--\ref{sec:conclusion}, is the prompt of the LLM-based agent.
Each mathematical claim is accompanied by a marker \autorocqfake{X} referring to its autoformalization in Rocq.
For each occurrence of the command \verb|\autorocq|, the agent proves each claim in a single Rocq file \texttt{aaai2027.v} without stopping until all claims are proven.
It reuses as many definitions as possible, checks the validity of the proofs using Rocq-MCP~\cite{rocqmcp2026} and uses no assumptions beyond the standard classical axioms.
Furthermore, to reduce the token count, the agent does not empirically check the correctness of the statements and proceeds directly with the Rocq proof.
To avoid data contamination, the agent only reads the \LaTeX{} and \texttt{aaai2027.v} files.

\section{Abstract Satisfaction}
\label{sec:abstract-satisfaction}

\textit{Abstract interpretation} is a framework for the sound analysis of computer programs by overapproximation of their semantics~\cite{cousot2021principles,cousot-abstract-1977}.
\textit{Abstract satisfaction} is the generalization of constraint solving to abstract interpretation.
It is studied in, e.g. \cite{gotlieb:hal-00807856,pelleau-constraint-2013,dsilva-abstract-2014,TPLP2020-Talbot} but a similar treatment was already used by~\citet{benhamou-heterogeneous-1996} for mixed constraint solving.
As our work is relevant to both the abstract interpretation and constraint programming communities, we place ourselves in the framework of abstract satisfaction which intersects both.
To keep the paper accessible to both communities, we bridge the terminologies when it is useful.

The main mathematical object in abstract satisfaction is \textit{lattice theory}~\cite{davey-introduction-2002}.
In short, a lattice is a partially ordered set $\langle L, \leq \rangle$ where every pair of elements $x,y \in L$ has a least upper bound in $L$, denoted $x \sqcup y \in L$ (join operation), and a greatest lower bound in $L$, denoted $x \sqcap y \in L$ (meet operation); examples in this paper include the concrete domain $\langle \powerset(\mathbf{Asn}), \subseteq \rangle$ below and the lattice of intervals $\langle I, \preceq \rangle$ in Section~\ref{sec:iad}.
The bottom element $\bot \in L$ is the least element of $L$, and the top element $\top \in L$ is the greatest element of $L$---but they do not always exist.
A lattice is \textit{complete} if every subset $S \subseteq L$ has a least upper bound and a greatest lower bound.

In the following, we consider constraint programming over integer variables only.
Let $X$ be a finite set of variables.
For the purposes of this paper, the constraints under consideration are of the shape $x = y \odot z$ where $\odot \in \mathbf{OP} = \{+,-,\cdot,\textnormal{fdiv},\textnormal{cdiv},\textnormal{tdiv},\textnormal{ediv},\textnormal{fdiv}^+\}$, and $x$, $y$ and $z$ are pairwise distinct variables.
We denote by $\mathbf{C}$ the set of all such constraints.
In particular, we consider four division operations: the floor ($\textnormal{fdiv}$), ceiling ($\textnormal{cdiv}$), truncated ($\textnormal{tdiv}$) and Euclidean ($\textnormal{ediv}$) division operations.
We also consider the special variant $\textnormal{fdiv}^+$ which enforces a positive denominator; its propagator is the building block of all division propagators.
An \textit{assignment} is a map $\mathit{asn}\in X \to \mathbb{Z}$, and we denote the set of all assignments by $\mathbf{Asn}$.
We equip the set of subsets of assignments with the inclusion order $\langle \powerset(\mathbf{Asn}), \subseteq \rangle$ and call it the \textit{concrete domain}.
{It is a complete lattice where the join is the set union, the meet is the set intersection, bottom is $\{\}$ and top is $\mathbf{Asn}$.}


The set of solutions of each constraint is given by the function $\mathit{rel} \in \mathbf{C} \to \mathcal{P}(\mathbf{Asn})$ defined as follows:
\begin{displaymath}
\begin{array}{l}
\mathit{rel}(x = y + z) \eqdef \{ a \in \mathbf{Asn} \;|\; a(x) = a(y) + a(z) \} \\
\mathit{rel}(x = y - z) \eqdef \{ a \in \mathbf{Asn} \;|\; a(x) = a(y) - a(z) \} \\
\mathit{rel}(x = y \cdot z) \eqdef \{ a \in \mathbf{Asn} \;|\; a(x) = a(y) \cdot a(z) \} \\
\mathit{rel}(x=\textnormal{fdiv}(y,z)) \eqdef \{a \in \mathbf{Asn}^{\neq} \;|\; a(x) = \lfloor\frac{a(y)}{a(z)}\rfloor \} \\
\mathit{rel}(x=\textnormal{cdiv}(y,z)) \eqdef \{a \in \mathbf{Asn}^{\neq} \;|\; a(x) = \lceil\frac{a(y)}{a(z)}\rceil \}\\[0.1cm]
\mathit{rel}(x=\textnormal{tdiv}(y,z)) \eqdef \\
\qquad \{a \in \mathbf{Asn}^{\neq} \;|\;
a(x)=\begin{cases}
    \lfloor\frac{a(y)}{a(z)}\rfloor&\text{if }\frac{a(y)}{a(z)}\geq 0\\
    \lceil\frac{a(y)}{a(z)}\rceil&\text{if }\frac{a(y)}{a(z)}< 0\\
\end{cases}\}\\[0.2cm]
\mathit{rel}(x=\textnormal{ediv}(y,z)) \eqdef \\
\qquad \{a \in \mathbf{Asn}^{\neq} \;|\;
a(x)=\begin{cases}
    \lfloor\frac{a(y)}{a(z)}\rfloor&\text{if }a(z)> 0\\
    \lceil\frac{a(y)}{a(z)}\rceil&\text{if }a(z)< 0\\
\end{cases} \}\\
\mathit{rel}(x=\textnormal{fdiv}^+(y,z)) \eqdef \mathit{rel}(x=\textnormal{fdiv}(y,z)) \cap \mathbf{Asn}^> \\
\end{array}
\end{displaymath}
\noindent
where $\mathbf{Asn}^\diamond = \{a \in \mathbf{Asn} \;|\; a(z) \diamond 0\}$, $\frac{y}{z}$ is the division in the real numbers, $\lfloor . \rfloor \in \mathbb{R} \to \mathbb{Z}$ is the floor function and $\lceil . \rceil \in \mathbb{R} \to \mathbb{Z}$ the ceiling function.
For efficiency, the four division functions can be implemented without relying on floating-point arithmetic using truncated integer division as shown by~\citet{leijen-division-2001}.

Given a constraint $c$, its \textit{concrete propagator} is the function $\sem{}{c} \in \powerset(\mathbf{Asn}) \to \powerset(\mathbf{Asn})$ defined as $\sem{}{c}P \eqdef P \cap \mathit{rel}(c)$.
For example, given the set of assignments $P = \{\{x \mapsto 0, y \mapsto 0, z \mapsto 0\}, \{x \mapsto 1, y \mapsto 1, z \mapsto 1\}\}$, we have $\sem{}{x = y + z}P = \{\{x \mapsto 0, y \mapsto 0, z \mapsto 0\}\}$; the unsatisfiable assignments are filtered out.
The functions $\sem{}{.}$ are \textit{lower closure operators}: they are idempotent ($\sem{}{c}(\sem{}{c}P) = \sem{}{c}P$), monotone ($P \subseteq P' \Rightarrow \sem{}{c}P \subseteq \sem{}{c}P'$) and reductive ($\sem{}{c}P \subseteq P$) for all $c \in \mathbf{C}$ and $P,P' \in \mathcal{P}(\mathbf{Asn})$---referred to as \textit{closure operators} in the following.
The set of solutions of a set of constraints $\{c_1,\ldots,c_n\}$ is given by the greatest fixpoint $\mathbf{gfp}~\sem{}{c_1} \circ \ldots \circ \sem{}{c_n}$.
Note that because each constraint removes all unsatisfiable assignments, we reach the fixpoint after one iteration, that is, the composition $\sem{}{c_1} \circ \ldots \circ \sem{}{c_n}$ is itself a closure operator~\autorocq{} (see e.g. \citet{dsilva-abstract-2014}), but this is not a generally true property of closure operators.

As enumerating all possible assignments is not an efficient procedure---or even possible in case of infinite domains---we rely on abstractions of the concrete domain $\mathcal{P}(\mathbf{Asn})$.
An \emph{abstract domain} $\langle A, \leq \rangle$ is a lattice approximating the concrete domain.
By abuse of notation, we will sometimes refer to a lattice $\langle A, \leq \rangle$ simply as $A$, leaving the order implicit.
For generality, let $\langle C, \preceq \rangle$ be any lattice that the lattice $A$ approximates.
The relationship between $C$ and $A$ is formally defined by the concept of Galois connection $C \galois{\alpha}{\gamma} A$, where $\alpha \in C \to A$ is called the \emph{abstraction function} and $\gamma \in A \to C$ the \emph{concretization function}.
The pair $\langle \alpha, \gamma \rangle$ is a Galois connection iff $\forall{c \in C},~\forall{a \in A},~\alpha(c) \leq a \Leftrightarrow c \preceq \gamma(a)$.
Although Galois connections are rarely explicitly mentioned in constraint programming literature, as we show next, various local consistency conditions are actually induced by Galois connections.
In the following, we consider the Cartesian and interval abstractions overapproximating the concrete domain $\mathcal{P}(\mathbf{Asn})$.

\subsection{Cartesian Abstraction}

In constraint programming, it is frequent to directly define a discrete constraint network using a Cartesian abstraction of the variables' domains.
A \textit{constraint network} is a pair $\langle d, C \rangle$ such that $d \in X \to \mathcal{P}(\mathbb{Z})$ is the \textit{domain function} and $C \subseteq \mathbf{C}$ a finite set of constraints.
The set of solutions of a constraint network is:
\begin{displaymath}
\begin{array}{l}
\mathit{sol}(d, C) \eqdef \{\mathit{asn} \in \mathbf{Asn} \;|\; \\
\quad \forall{c \in C},~\mathit{asn} \in \mathit{rel}(c) \land \forall{x \in X},~\mathit{asn}(x) \in d(x)\}
\end{array}
\end{displaymath}
\noindent
A domain function is \textit{bottom} (in particular, it has no solution) if at least one variable has an empty domain:
\begin{displaymath}
\isbotx{d} \eqdef \exists{x \in X},~d(x) = \{\}
\end{displaymath}
From this predicate, we define the equivalence $\sim_\times \subseteq (X \to \mathcal{P}(\mathbb{Z})) \times (X \to \mathcal{P}(\mathbb{Z}))$ where all bottom domain functions are viewed as equivalent:
\begin{displaymath}
d \sim_\times d' \eqdef (\isbotx{d} \land \isbotx{d'}) \lor d = d'
\end{displaymath}
\noindent
The structure $\mathbf{D} = \langle (X \to \mathcal{P}(\mathbb{Z}))/ {\sim_\times}, \leq \rangle$ is a complete lattice where the order is defined pointwise with care for the bottom equivalence class\footnote{By abuse of notation, we write $d\in\mathbf{D}$ to actually refer to its equivalence class $[d]_{\sim_\times}\in\mathbf{D}$---and similarly for any lattice with a bottom equivalence class in this paper.} ($d \leq d' \eqdef \isbotx{d} \lor \forall{x \in X},~d(x) \subseteq d'(x)$)~\autorocq{}.
The lattice $\mathbf{D}$ is a Cartesian abstraction of $\powerset(\mathbf{Asn})$, and the abstract and concrete domains are connected by the Galois connection $\powerset(\mathbf{Asn}) \galois{\alpha_\times}{\gamma_\times} \mathbf{D}$ defined as:
\begin{displaymath}
\begin{array}{l}
\alpha_\times(P) \eqdef x \in X \mapsto \{\mathit{asn}(x) \;|\; \mathit{asn} \in P\} \\
\gamma_\times(d) \eqdef \{ \mathit{asn} \in \mathbf{Asn} \;|\; \forall{x \in X}, \mathit{asn}(x) \in d(x) \}
\end{array}
\end{displaymath}
The pair $\langle \alpha_\times, \gamma_\times \rangle$ is a Galois connection~\autorocq{}. For instance, let $P = \{\{x \mapsto 1, y \mapsto 1, z \mapsto -1\}, \{x \mapsto 2, y \mapsto 1, z \mapsto 2\}\}$. Then $\alpha_\times(P) = \{x \mapsto \{1,2\}, y \mapsto \{1\}, z \mapsto \{-1,2\}\}$, and $\gamma_\times(\alpha_\times(P))$ is an overapproximation of $P$: it contains $P$, but also $\{x \mapsto 1, y \mapsto 1, z \mapsto 2\}$ and $\{x \mapsto 2, y \mapsto 1, z \mapsto -1\}$, which are not in $P$.
For each constraint $c$, we can leverage this Galois connection to obtain a \textit{propagator} function $\sem{\times}{c} \in \mathbf{D} \to \mathbf{D} \eqdef \alpha_\times \circ \sem{}{c} \circ \gamma_\times$ overapproximating the concrete propagator $\sem{}{c}$.
In the following, any function approximating $\sem{}{c}$ is called a propagator; we discuss their properties below.
In constraint programming, the propagators $\sem{\times}{.}$ are exactly the ones enforcing generalized arc consistency (GAC) as shown by~\citet{gotlieb:hal-00807856,pelleau-constraint-2013}.
This definition with Galois connection entails that $\sem{\times}{c}$ is the best propagator for $c$; and indeed, GAC is the strongest consistency when considering constraints individually.
However, the functions $\alpha_\times$ and $\gamma_\times$ are impractical as they enumerate all possible combinations of values.
Therefore, we seek to implement a propagator $p_c$ equivalent to $\sem{\times}{c}$ without relying on those.

However, for efficiency, it is not always possible to preserve equivalence w.r.t. $\sem{\times}{.}$.
Nonetheless, non-equivalent propagators must be \textit{sound}: they must not discard solutions of the constraint implemented.
More formally, we compare the strength of propagators $p,p' \in A \to A$ using the pointwise order $p~\dot{\leq}~p' \eqdef \forall{a \in A},~p(a) \leq p'(a)$ indicating that $p$ is stronger than $p'$.
A propagator $p_c$ implementing a constraint $c$ is sound whenever $\sem{\times}{c}~\dot{\leq}~p_c$.
In more general terms, given a Galois connection $\mathcal{P}(\mathbf{Asn}) \galois{\alpha}{\gamma} A$ and a constraint $c$, a propagator $p_c \in A \to A$ is sound\footnote{In abstract interpretation, this definition of soundness was already defined by~\citet{cousot-systematic-1979}, and $\alpha \circ \sem{}{c} \circ \gamma$ was called ``best correct upper approximation''.} iff:
\begin{displaymath}
\alpha \circ \sem{}{c} \circ \gamma~\dot{\leq}~p_c. \tag*{\text{(soundness)}}
\end{displaymath}
We call the reverse inequality \textit{abstract completeness}:
\begin{displaymath}
\alpha \circ \sem{}{c} \circ \gamma~\dot{\geq}~p_c \tag*{\text{($\alpha$-completeness)}}
\end{displaymath}
i.e. an $\alpha$-complete propagator discards at least everything $\alpha \circ \sem{}{c} \circ \gamma$ discards
%\footnote{This property does not guarantee the propagator extracts a solution of the constraint $c$, as the abstraction function $\alpha$ might introduce overapproximation. We call ``concrete completeness'' the property $\sem{}{c}~\dot{\supseteq}~\gamma \circ p_c \circ \alpha$ which guarantees the propagator generates an underapproximation of the solution space. It is notably used for inner tests in continuous constraint solving~\cite{granvilliers-realpaver:-2006}.}
(and possibly more, including solutions).
A propagator that is sound and $\alpha$-complete is called the \textit{best propagator}.
If $\alpha$-completeness is not satisfied, a propagator is typically required to be the best on assignments:
\begin{displaymath}
(\alpha \circ \sem{}{c} \circ \gamma)a = (p_c)a \tag*{\text{(best on assignments)}}
\end{displaymath}
for all $a \in A, \mathit{asn} \in \mathbf{Asn}$ where $\gamma(a) = \{\mathit{asn}\}$.
This property is called ``checking'' in~\cite{schulte-efficient-2008}.
Additional properties of propagators include reductivity, monotonicity and idempotence, see e.g.~\cite{saraswat-semantic-1991,apt-essence-1999,schulte-tack-weakly-prop-2009}.
In particular, GAC propagators have all three properties as shown by the following proposition.
\begin{proposition}[\autorocq{}]
For any Galois connection $A \galois{\alpha}{\gamma} B$, if $f \in A \to A$ is a closure operator, then so is $\alpha \circ f \circ \gamma$.
\label{galois-closure-proposition}
\end{proposition}
\begin{proof}
Monotonicity follows from the monotonicity of $\alpha$, $f$ and $\gamma$. Reductivity follows from the monotonicity of $\alpha$ and the reductivity of $f$ and of $\alpha\circ\gamma$; indeed $\alpha\circ f\circ\gamma \leq \alpha\circ\gamma \leq \mathit{id}$. Concerning idempotence, $\alpha\circ f\circ\gamma\circ\alpha\circ f\circ\gamma \leq \alpha\circ f\circ\gamma$ by reductivity of $\alpha\circ f\circ\gamma$. Conversely, $\alpha\circ f\circ\gamma = \alpha\circ f^2\circ\gamma \leq \alpha\circ f\circ\gamma\circ\alpha\circ f\circ\gamma$, where the equality follows from idempotence of $f$, and the inequality from $\gamma\circ\alpha$ being extensive and $\alpha$ and $f$ being monotone.
\end{proof}
\noindent
Since $\sem{}{c}$ is a closure operator, so is $\sem{\times}{c}$.
As a corollary, proving a propagator $p_c \in \mathbf{D} \to \mathbf{D}$ to be the best is sufficient to prove it is also a closure operator.

So far, we have considered propagators individually, but all definitions can be lifted to constraint networks.
In particular, constraint propagation of $\langle d, \{c_1,\ldots,c_n\}\rangle$ is the computation of the greatest fixpoint $\mathbf{gfp}~\sem{\times}{c_1} \circ \ldots \circ \sem{\times}{c_n}$ below~$d$.
The functional composition of sound propagators is sound~\autorocq{} (see e.g. \citet{mine-tutorial-2017}): this is important as it means it suffices to prove soundness independently for each propagator.
Monotonicity and reductivity are also preserved by composition, which guarantee the existence of the greatest fixpoint on complete lattices (Knaster--Tarski theorem).
As long as the propagators are executed fairly, their greatest mutual fixpoint is the same for every order of execution~\cite{cousot-asynchronous-1977,apt-essence-1999}~\autorocq{}.
This fact has been used to design various \textit{propagation algorithms} to accelerate the computation of the fixpoint~\cite{schulte-efficient-2008,propagation-guido-tack-2009}.

\section{Interval Abstraction}
\label{sec:iad}

The abstraction $\mathbf{D}$ can be too costly for large domains or even incomputable for infinite domains.
In exchange for a loss in precision, the interval abstraction $\mathbf{I}$ offers very efficient propagators and a lightweight memory footprint.
Our definition is slightly different from the one commonly found (e.g.~\citet{cousot2021principles,mine-tutorial-2017}) as we also allow for any pair of integers $(\ell,u)$ such that $\ell > u$; we call \emph{empty} any such interval.
If we restrict the abstract domain to non-empty intervals with a special element $\bot$, the result of every interval operation needs to be normalized by a function\footnote{$\tif{b}{X}{Y}$ returns $X$ if the expression $b$ is true and $Y$ otherwise.} $\mathit{itv}(\ell, u) \eqdef \tif{\ell > u}{\bot}{[\ell,u]}$, which creates a discrepancy between theory (only one representation of an empty interval) and practice (multiple representations).
Practical implementations do not always normalize, but it leads to unwarranted overapproximation in the join operation, which we rely on to obtain propagators for the integer division constraints.
In addition, we allow for infinite bounds, which are not often supported in discrete constraint solvers; in this case, we also call empty any interval with $\ell = \infty$ or $u = -\infty$, as it contains no integer.

Let $\mathbb{Z}^{\infty} \eqdef \mathbb{Z} \cup \{-\infty,\infty\}$ and $I = \mathbb{Z}^{\infty} \times \mathbb{Z}^{\infty}$ the set of intervals.
The following operations are standard on intervals:
\begin{itemize}
\item $[a,b] \preceq [c,d] \eqdef a \geq c \land b \leq d$,
\item $[a,b] \curlyvee [c,d] \eqdef[\min\{a,c\}, \max\{b,d\}]$,
\item $[a,b] \curlywedge [c,d] \eqdef [\max\{a,c\}, \min\{b,d\}]$.
\end{itemize}
The structure $\langle I, \preceq, \curlyvee, \curlywedge \rangle$ is a lattice~\autorocq{}~\cite{birkhoff-lattice-1967}.
The meet operation behaves as expected in the presence of empty intervals.
This is not the case for the join operation, which may return a non-empty interval even if both inputs are empty.
For example, $[2,1] \curlyvee [1,0]=[1, 1]$, which unnecessarily overapproximates the result that should represent an empty interval.
Moreover, if only one input is empty, the join may still introduce an unnecessary overapproximation, e.g.\ $[1,0]\curlyvee[2,3]=[1,3]$.
The order is also suboptimal as $[1,0]$ and $[3,2]$ are incomparable although they both represent an empty set.

To remedy this situation, we rely on the predicate $\mathit{isbot} \in I \to \{\mathit{true},\mathit{false}\}$ to classify empty and non-empty intervals: $\isbot{\ell,u} \eqdef (\ell > u \lor \ell = \infty \lor u = -\infty)$.
It can be used to define the equivalence relation $\sim \subseteq I \times I$:
\begin{displaymath}
[a,b] \sim [c,d] \eqdef (\isbot{a,b} \land \isbot{c, d}) \lor [a,b]=[c,d].
\end{displaymath}
The lattice $\widetilde{I} = \langle I/{\sim}, \sqsubseteq, \sqcup, \sqcap \rangle$ views all empty intervals as equivalent and is defined as:
\begin{displaymath}
\begin{array}{l}
[a,b] \sqsubseteq [c,d] \eqdef \isbot{a,b} \lor [a,b] \preceq [c,d] \\[0.2cm]
[a,b] \sqcup [c,d] \eqdef \tifbegin{\isbot{a,b}}{[c,d]}\\
\;\phantom{[a,b] \sqcup [c,d] \eqdef }\tifcase{\isbot{c,d}}{[a,b]} \\
\;\phantom{[a,b] \sqcup [c,d] \eqdef }\tifend{[a,b] \curlyvee [c,d]}\\[0.2cm]
[a,b] \sqcap [c,d] \eqdef [a,b] \curlywedge [c,d]\\
\end{array}
\end{displaymath}
Further, it is a complete lattice~\autorocq{} with a top element $\top = [-\infty, \infty]$ representing the largest interval, and a bottom element $\bot$ which can be represented by any empty interval.
We use $[\infty, -\infty]$ as the representative element of the equivalence class of empty intervals.
There is a Galois connection $\mathcal{P}(\mathbb{Z}) \galois{\alpha_i}{\gamma_i} \widetilde{I}$ defined by:
\begin{displaymath}
\begin{array}{l}
  \alpha_i(S) \eqdef [\inf S, \sup S] \quad
  \gamma_i([\ell, u]) \eqdef \{v \in \mathbb{Z} \;|\; \ell \leq v \leq u\}
\end{array}
\end{displaymath}
Recall that $\inf\,\empset =\infty$ and $\sup\,\empset =-\infty$. Moreover, for a non-empty set $S$, $\inf S=\min S$ if $S$ is lower-bounded and $\inf S=-\infty$ otherwise; similarly $\sup S=\max S$ if $S$ is upper-bounded and $\sup S=\infty$ otherwise.
The pair $\langle \alpha_i, \gamma_i \rangle$ is a Galois connection~\autorocq{}.
In other words, $\alpha_i(S)$ is the smallest interval whose concretization contains $S$. For instance, $\alpha_i(\{1,3,7\}) = [1,7]$, whose concretization $\gamma_i([1,7])=\{1,\ldots,7\}$ overapproximates $\{1,3,7\}$. Unbounded sets are represented by intervals with infinite bounds, e.g. $\alpha_i(\{v \in \mathbb{Z} \mid v \geq 0\}) = [0,\infty]$, and the empty set is represented by $\alpha_i(\{\}) = [\infty,-\infty]$.

We lift the interval lattice $\widetilde{I}$ to domain functions $X \to \widetilde{I}$ in order to represent the domain of each variable.
Similarly to $\mathbf{D}$, we have an equivalence class of bottom domain functions:
\begin{displaymath}
\begin{array}{l}
\isboti{d} \eqdef \exists{x \in X},~\mathit{isbot}(d(x))\\[0.1cm]
d \sim_\mathbf{I} d' \eqdef (\isboti{d} \land \isboti{d'}) \lor d = d'
\end{array}
\end{displaymath}
\noindent
The interval abstract domain is a lattice $\mathbf{I} = \langle (X \to \widetilde{I})/ {\sim_\mathbf{I}}, \dot{\sqsubseteq}, \dot{\sqcup}, \dot{\sqcap} \rangle$ where all operations are lifted pointwise from $\widetilde{I}$ with special care for the bottom equivalence class.
\begin{displaymath}
\begin{array}{l}
d \mathbin{\dot{\sqsubseteq}} d' \eqdef \isboti{d} \lor \forall{x \in X},~d(x) \sqsubseteq d'(x) \\[0.2cm]
d \mathbin{\dot{\sqcup}} d' \eqdef \tifbegin{\isboti{d}}{d'}\\
\;\phantom{d \sqcup d' \eqdef }\tifcase{\isboti{d'}}{d} \\
\;\phantom{d \sqcup d' \eqdef }\tifend{x \in X \mapsto d(x) \sqcup d'(x)}\\[0.2cm]
d \mathbin{\dot{\sqcap}} d' \eqdef x \in X \mapsto d(x) \sqcap d'(x)\\
\end{array}
\end{displaymath}
$\mathbf{I}$ is a complete lattice~\autorocq{}.
\noindent
The Galois connection $\mathbf{D} \galois{\alpha_\mathbf{I}} {\gamma_\mathbf{I}}\mathbf{I}$ formally shows the abstraction $\mathbf{I}$ is overapproximating $\mathbf{D}$:
\begin{displaymath}
  \begin{array}{l}
  \alpha_\mathbf{I}(d_\times) \eqdef x \in X \mapsto \alpha_i(d_\times(x)) \\
  \gamma_\mathbf{I}(d) \eqdef x \in X \mapsto \gamma_i(d(x))
  \end{array}
\end{displaymath}
\noindent
The pair $\langle \alpha_\mathbf{I}, \gamma_\mathbf{I} \rangle$ is a Galois connection~\autorocq{}.

\section{Interval Bound Propagation}
\label{sec:ibp}

\begin{figure*}[ht!]
  \centering
  \setlength{\fboxsep}{0.12cm}
  \setlength{\fboxrule}{0.6pt}

  \fbox{%
    \parbox{%
      \dimexpr\textwidth-2\fboxsep-2\fboxrule\relax
    }{%
      \centering
      \textbf{I. Arithmetic over $\mathbb{Z}^\infty$}\\
      \vspace{-0.5cm}
      \begin{displaymath}
      \begin{array}{l}
      {-x} \eqdef \begin{cases}
        {-x} & \text{if }x \in \mathbb{Z} \\
        \infty & \text{if } x = {-\infty} \\
        {-\infty} & \text{if } x = \infty
        \end{cases} \qquad
      x + y \eqdef \begin{cases}
        x + y & \text{if }x \in \mathbb{Z}, y \in \mathbb{Z}\\
        x & \text{if }x \notin \mathbb{Z} \\
        y & \text{if }x \in \mathbb{Z}, y \notin \mathbb{Z} \\
      \end{cases} \qquad
      x - y \eqdef \begin{cases}
        x - y & \text{if }x \in \mathbb{Z}, y \in \mathbb{Z}\\
        x & \text{if }x \notin \mathbb{Z} \\
        -{y} & \text{if }x \in \mathbb{Z}, y \notin \mathbb{Z} \\
      \end{cases} \\[0.6cm]
      x \cdot y \eqdef \begin{cases}
        x \cdot y & \text{if } x \in \mathbb{Z}, y \in \mathbb{Z} \\
        0 & \text{if } x = 0 \lor y = 0 \\
        \tif{\mathit{sgne}(x,y)}{\infty}{-\infty} & \text{otherwise} \\
      \end{cases} \qquad
      \floor{\frac{x}{y}} \eqdef \begin{cases}
        \floor{\frac{x}{y}} & \text{if } x \in \mathbb{Z}, y \in \mathbb{Z} \\
        \tif{x < 0}{{-1}}{0} & \text{if } y = \infty \\
        \tif{x > 0}{{-1}}{0} & \text{if } y = -\infty \\
        \tif{y > 0}{x}{{-}x} & \text{if }x \notin \mathbb{Z}, y \in \mathbb{Z} \\
      \end{cases} \\[1cm]
      \mathit{sgne}(x,y) \eqdef (x < 0) \Leftrightarrow (y < 0) \quad \textit{ (test if signs are identical) } \qquad
      \ceil{\frac{x}{y}} \eqdef {-}\floor{\frac{{-x}}{y}}\\[-0.2cm]
      \end{array}
      \end{displaymath}
      \begin{minipage}{0.2\textwidth}
      \begin{displaymath}
      \begin{array}{l}
      \textbf{II. Interval Arithmetic}\\[0.1cm]
      v \notin [a,b] \eqdef a > v \lor b < v \\
      \mathit{neqzero}([a,b]) \eqdef \\
      \qquad [\tif{a=0}{1}{a}, \tif{b=0}{{-1}}{b}] \\
      \mathit{neg}([a,b]) \eqdef [-b, -a] \\
      \mathit{add}([a,b], [c,d]) \eqdef [a + c, b + d] \\
      \mathit{sub}([a,b], [c,d]) \eqdef [a - d, b - c] \\
      \mathit{mul}([a,b], [c,d]) \eqdef \\
      \quad [\mathit{min} \{a \cdot c, a \cdot d, b \cdot c, b \cdot d\},\\
      \quad \phantom{[}\mathit{max}\{a \cdot c, a \cdot d, b \cdot c, b \cdot d\}]
      \end{array}
      \end{displaymath}
      \begin{displaymath}
      \begin{array}{l}
      \textbf{III. Addition and Subtraction Propagators}\\[0.1cm]
      \isem{}{x = y + z}d \eqdef \\
      \quad d(x) \leftarrow \mathit{add}(d(y), d(z)) \\
      \quad d(y) \leftarrow \mathit{sub}(d(x), d(z)) \\
      \quad d(z) \leftarrow \mathit{sub}(d(x), d(y)) \\
      \quad \textbf{return } d\\[0.2cm]

      \isem{}{x = y - z} \eqdef \isem{}{y = x + z} \\[0.2cm]
      \end{array}
      \end{displaymath}
      \begin{displaymath}
      \begin{array}{l}
      \textbf{VI. Multiplication Propagator}\\[0.1cm]
      \isem{2026}{x = y \cdot z}d \eqdef \\
      \quad d(x) \leftarrow \mathit{mul}(d(y), d(z)) \\
      \quad \textbf{if } 0 \notin d(x) \lor 0 \notin d(z) \textbf{ then}\\
      \qquad d = \isem{}{y = \textnormal{cdiv}(x,z)}d \\
      \qquad d = \isem{}{y = \textnormal{fdiv}(x,z)}d\\
      \quad \textbf{if } 0 \notin d(x) \lor 0 \notin d(y) \textbf{ then}\\
      \qquad d = \isem{}{z = \textnormal{cdiv}(x,y)}d \\
      \qquad d = \isem{}{z = \textnormal{fdiv}(x,y)}d \\
      \quad \textbf{return } d \\[0.2cm]
      \end{array}
      \end{displaymath}
      \end{minipage}%
      \hfill
      \begin{minipage}{0.56\textwidth}
      \begin{displaymath}
      \begin{array}{l}
      \textbf{IV. Floor Division Propagator ($z > 0$)}\\[0.1cm]
      \textbf{precondition: } zl \neq 0 \land zu \neq 0\\
      \mathit{fdiv}^{+}([yl,yu], [zl,zu]) \eqdef\\
      \quad [\mathit{min} \{\floor{\frac{yl}{zl}}, \floor{\frac{yl}{zu}}, \floor{\frac{yu}{zl}}, \floor{\frac{yu}{zu}}\}, \phantom{[}\mathit{max} \{\floor{\frac{yl}{zl}}, \floor{\frac{yl}{zu}}, \floor{\frac{yu}{zl}}, \floor{\frac{yu}{zu}}\}] \\[0.5cm]

      \mathit{fden}^{+}([xl,xu],[yl,yu]) \eqdef \\
      \quad z = [1, \infty] \\
      \quad \textbf{if } xl > 0 \textbf{ then } z \leftarrow [-\infty, \floor{\frac{yu}{xl}}] \\[0.1cm]
      \quad \textbf{else if } xl \neq 0 \textbf{ then } z \leftarrow [\ceil{\frac{yu}{xl}}, \infty] \\[0.1cm]
      \quad \textbf{else if } yu < 0 \textbf{ then } \textbf{return } \bot \\
      \quad \textbf{if } xu > {-1} \textbf{ then } z \leftarrow [\floor{\frac{yl}{xu + 1}}+1, \infty] \\
      \quad \textbf{else if } xu \neq {-1} \textbf{ then } z \leftarrow [-\infty, \ceil{\frac{yl}{xu + 1}}-1] \\
      \quad \textbf{else if } yl \geq 0 \textbf{ then } \textbf{return } \bot \\
      \quad \textbf{return } z\\[0.3cm]

      \mathit{fnum}^{+}([xl,xu],[zl,zu]) \eqdef \\
      \quad \textbf{return } [\mathit{min} \{xl \cdot zl, xl \cdot zu\},\\
      \quad \phantom{\textbf{return } [}\tif{xu \geq 0}{(xu \cdot zu) + (zu - 1)}{((xu+1)\cdot zl)-1}]\\[0.3cm]

      \isem{}{x = \textnormal{fdiv}^{+}(y, z)}d \eqdef \\
      \quad d(z) \leftarrow \mathit{fden}^{+}(d(x), d(y)) \\
      \quad d(y) \leftarrow \mathit{fnum}^{+}(d(x), d(z)) \\
      \quad d(x) \leftarrow \mathit{fdiv}^{+}(d(y), d(z)) \\
      \quad \textbf{return } d\\[0.3cm]

      \mathit{zneg}_{xy}(d) \eqdef d[x \mapsto \mathit{neg}(d(x)), y \mapsto \mathit{neg}(d(y))]\\
      \mathit{pos}_x(d) \eqdef d[x \mapsto d(x) \sqcap [0, \infty]] \\
      \mathit{neg}_x(d) \eqdef d[x \mapsto d(x) \sqcap [-\infty, 0]] \\[0.3cm]
      \end{array}
      \end{displaymath}
      \end{minipage}\\
      \textbf{V. Integer Division Propagators}
      \begin{displaymath}
      \begin{array}{l}
      \isem{}{x = \textnormal{fdiv}(y, z)} \eqdef \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \mathbin{\ddot{\sqcup}} (\mathit{zneg}_{yz} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{yz})\\
      \isem{}{x = \textnormal{cdiv}(y, z)} \eqdef (\mathit{zneg}_{xy} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{xy}) \mathbin{\ddot{\sqcup}} (\mathit{zneg}_{xz} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{xz})\\
      \isem{}{x = \textnormal{ediv}(y, z)} \eqdef \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \mathbin{\ddot{\sqcup}} (\mathit{zneg}_{xz} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{xz})\\
      \isem{}{x = \textnormal{tdiv}(y, z)} \eqdef \hfill \textit{(see also appendix of~\citet{autocp-2026} for a more efficient variant.)}\\
        \quad \phantom{\mathbin{\ddot{\sqcup}}\; \mathit{zneg}_{xz} \circ }\;\; (\isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{pos}_y) \hfill \textit{(quadrant 1: } y=[0,\infty], z=[1,\infty]\textit{)} \\
        \quad \mathbin{\ddot{\sqcup}}\; (\mathit{zneg}_{xz} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{xz} \circ \mathit{pos}_y) \hfill \textit{(quadrant 2: } y=[0,\infty], z=[-\infty, -1]\textit{)}\\
        \quad \mathbin{\ddot{\sqcup}}\; (\mathit{zneg}_{xy} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{xy} \circ \mathit{neg}_y) \hfill \textit{(quadrant 3: } y=[-\infty, 0], z=[1, \infty]\textit{)}\\
        \quad \mathbin{\ddot{\sqcup}}\; (\mathit{zneg}_{yz} \circ \isem{}{x = \textnormal{fdiv}^{+}(y, z)} \circ \mathit{zneg}_{yz} \circ \mathit{neg}_y) \hfill \textit{(quadrant 4: } y=[-\infty, 0], z=[-\infty, -1]\textit{)}
      \end{array}
      \end{displaymath}
    }
  }
  \caption{Definition of interval propagators.}
  \label{def-propagators}
\end{figure*}

Our goal is to define a collection of sound, \emph{efficient} propagators $\isem{}{x = y \odot z}$ for each $\odot \in \mathbf{OP}$ that are also the best possible ones. We achieve this for the addition, the subtraction and the four division operators, but not for multiplication, for which we only propose an efficient sound approximation $\isem{2026}{x = y \cdot z}$.
The best interval propagator for any constraint $c$ is defined as:
\begin{displaymath}
\isem{\mathit{best}}{c} \eqdef \alpha_\mathbf{I} \circ \sem{\times}{c} \circ \gamma_\mathbf{I}
\end{displaymath}

Similarly to $\langle \alpha_\times, \gamma_\times \rangle$ which induces GAC, $\langle \alpha_\mathbf{I}, \gamma_\mathbf{I} \rangle$ induces bounds($\mathbb{Z}$) consistency~\cite{schulte-bound-domain-same-2005}, which is classically defined on bounded intervals.
A sound and reductive propagator $p_c \in \mathbf{I} \to \mathbf{I}$ enforces bounds($\mathbb{Z}$) consistency on a constraint $c$ iff for all $d \in \mathbf{I}$ with finite bounds such that $p_c(d)$ is not bottom, for all $x \in X$ and $v \in \{\ell,u\}$ for $[\ell,u] = p_c(d)(x)$, there exists $\mathit{asn} \in \mathit{rel}(c)$ such that $\mathit{asn}(x) = v \land \forall{y \in X},~\mathit{asn}(y) \in p_c(d)(y)$.
As shown by~\citet{gotlieb:hal-00807856,pelleau-constraint-2013}, a sound and reductive propagator $p_c$ enforces bounds($\mathbb{Z}$) consistency iff $p_c(d) = \isem{\mathit{best}}{c}(d)$ for all $d \in \mathbf{I}$ with finite bounds~\autorocq{}.
Hence, requiring $p_c = \isem{\mathit{best}}{c}$ on all domain functions generalizes bounds($\mathbb{Z}$) consistency to infinite bounds.

We depict in Figure~\ref{def-propagators} the interval propagators for the different constraints.
In order to make the algorithms more concise, we rely on the operator $d(x) \leftarrow E$ which updates the domain of $x$ with the result of the expression $E$ and returns from the current control flow if the updated interval is empty.
It is desugared to:
\begin{displaymath}
d(x) \leftarrow E \eqdef
\begin{array}{l}
d(x) = d(x) \sqcap E \\
\textbf{if } \isbotd{d(x)} \textbf{ then return } d
\end{array}
\end{displaymath}
Similarly, we have $a \leftarrow E$ when $a$ is an interval, which returns $a$ whenever it is bottom.

\textbf{Figure~\ref{def-propagators}-I (Arithmetic over $\mathbb{Z}^\infty$).} The operators on extended integers $\mathbb{Z}^\infty$ are the usual operators in $\mathbb{Z}$ extended to the infinite cases.
If an operand of $+$ or $-$ is infinite, the result is determined by that operand, with priority to the left one; hence $+$ is not commutative ($\infty + (-\infty) = \infty$, $(-\infty) + \infty = -\infty$).
This is harmless: opposite infinities only meet when an input interval is empty, and then the domain function is already $\bot$, and so is the result, since propagators are reductive.
For example, $\mathit{add}([-\infty, 1], [\infty, 2]) = [-\infty + \infty, 1 + 2] = [-\infty, 3]$ is not empty, but this does not matter since the input $[\infty, 2]$ is.
For $\cdot$, $0$ is absorbing and otherwise the rule of signs applies.
For $\lfloor \cdot / \cdot \rfloor$, when one operand is finite, the conventions follow the limits, e.g.\ $\lfloor x/\infty \rfloor$ is $-1$ if $x < 0$ and $0$ otherwise.
(Note that, although the definition of $\lfloor x/y \rfloor$ does not exclude $y = 0$, we never divide by $0$; see the explanation of Figure~\ref{def-propagators}-IV below for more details.)

\textbf{Figure~\ref{def-propagators}-II (Interval arithmetic).}
The test $v \notin [a,b]$ checks whether $v$ lies outside $[a,b]$, and $\mathit{neqzero}([a,b])$ removes $0$ from the bounds of $[a,b]$, yielding the smallest interval containing its non-zero elements.
The other functions compute the smallest interval containing all results of the corresponding operation on the elements of the (non-empty) input intervals~\autorocq{}; for $\mathit{mul}$, the extrema are reached at the corners.

\textbf{Figure~\ref{def-propagators}-III (Addition and subtraction propagators).} Each variable is updated using the constraint solved for it ($y = x - z$, $z = x - y$), and subtraction is reduced to addition.
They are the best propagators~\autorocq{}, which is a well-known fact~(e.g. \citet{choi-finite-2006}).

\textbf{Figure~\ref{def-propagators}-IV (Floor division propagator ($z > 0$)).} We define a propagator for $x = \floor{\frac{y}{z}}$ when the denominator $z$ is positive.
This propagator serves as a building block for the four general division propagators.
The propagator $\isem{}{ x = \textnormal{fdiv}^+(y,z)}$ applies $\mathit{fden}^+$, $\mathit{fnum}^+$ and $\mathit{fdiv}^+$ in sequence, each update using the domains refined by the previous ones.
Note that divisors that appear in the propagator are never zero: in $\mathit{fden}^+$, divisions by $x_\ell$ and $x_u + 1$ only occur in branches where they are non-zero, and since $\mathit{fden}^+$ restricts $z$ to $[1, \infty]$ first, the precondition of $\mathit{fdiv}^+$ always holds.

\begin{theorem}[Best abstraction of $\textnormal{fdiv}^+$~\autorocq{}]\label{fdiv-pos-best}
We have:
\begin{displaymath}
\isem{}{x = \textnormal{fdiv}^+(y,z)} = \isem{\mathit{best}}{x = \textnormal{fdiv}^+(y,z)}
\end{displaymath}
\end{theorem}
\begin{proof}
Let $d \in \mathbf{I}$, with finite bounds $d(x) = [x_\ell, x_u]$, $d(y) = [y_\ell, y_u]$ and $d(z) = [z_\ell, z_u]$ (infinite ones are handled similarly), and let $d' \eqdef \isem{}{x = \textnormal{fdiv}^+(y,z)}d$.
We show that every solution in $d$, i.e. every $\mathit{asn} \in \mathit{rel}(x = \textnormal{fdiv}^+(y,z))$ with $\mathit{asn}(v) \in d(v)$ for all $v \in X$, is a solution in $d'$ (soundness), and that each bound of $d'(x)$, $d'(y)$ and $d'(z)$ is the value of that variable in a solution in $d$ ($\alpha$-completeness).

\emph{Soundness.} For integers $x$, $y$ and $z \geq 1$, $x = \lfloor y/z \rfloor$ is equivalent to $x \cdot z \leq y \leq (x+1) \cdot z - 1$.
The functions $\mathit{fden}^+$ and $\mathit{fnum}^+$ solve these inequalities for $z$ and $y$, respectively, using the bounds of the other two variables: for instance, $\mathit{fden}^+$ solves $x_\ell \cdot z \leq y_u$ and $y_\ell + 1 \leq (x_u+1) \cdot z$, the signs of $x_\ell$ and $x_u + 1$ determining whether they give an upper or a lower bound on $z$.
The function $\mathit{fdiv}^+$ computes the extrema of $\lfloor y/z \rfloor$, which are reached at the corners of the domains of $y$ and $z$, since $\lfloor y/z \rfloor$ is monotone in each argument.
Hence, no update removes a solution.

\emph{$\alpha$-completeness.} Assume $d'$ is not bottom, the claim being trivial otherwise.
For $c \in d(z)$ with $c \geq 1$, by the equivalence above, the solutions in $d$ mapping $z$ to $c$ are those mapping $y$ to some $b$ in $W(c) \eqdef d(y) \sqcap [x_\ell \cdot c, (x_u+1) \cdot c - 1]$ and $x$ to $\lfloor b/c \rfloor$ (which belongs to $d(x)$).
As $d'$ is not bottom, one can show that $W(c)$ is non-empty iff $c \in d(z) \sqcap \mathit{fden}^+(d(x), d(y)) = d'(z)$, so that every value of $d'(z)$ is the value of $z$ in a solution.
Moreover, by case analysis on the signs of $x_\ell$ and $x_u + 1$, one can show that each bound of $d'(y)$ belongs to $W(c)$ for some endpoint $c$ of $d'(z)$.
Similarly, by case analysis on the signs of the bounds of $d'(y)$ and by soundness, each bound of $d'(x)$ is $\lfloor b/c \rfloor$ for some endpoint $c$ of $d'(z)$ and some $b \in W(c)$.
\end{proof}
\begin{example}
    Let $d(x) = [0,2]$, $d(y) = [3,9]$ and $d(z) = [1,3]$. First, since $x_u=2>-1$, $\mathit{fden}^+$ yields $z \geq \lfloor 3/(2+1) \rfloor + 1 = 2$, hence $d(z) = [2,3]$. Then, $\mathit{fnum}^+$ yields $0\leq y \leq 2 \cdot 3 + (3 - 1) = 8$, hence $d(y) = [3,8]$. Finally, $\mathit{fdiv}^+$ yields $x \in [\lfloor 3/3 \rfloor, \lfloor 8/2 \rfloor] = [1,4]$, hence $d(x) = [1,2]$. Each bound of the result is reached by a solution: $(x,y,z) = (1,3,2)$ and $(2,8,3)$.
\end{example}

\textbf{Figure~\ref{def-propagators}-V (Integer division propagators).}
All four division propagators are defined on top of $\isem{}{x = \textnormal{fdiv}^+(y,z)}$: each division is split into cases according to the signs of its arguments.
Each case is reduced to $\isem{}{x = \textnormal{fdiv}^+(y,z)}$ by negating some variables with $\mathit{zneg}$, and/or by restricting the sign of $y$ (with $\mathit{pos}_y$ or $\mathit{neg}_y$), and the cases are combined by the pointwise join (given $p, p' \in \mathbf{I} \to \mathbf{I}$, $p~\ddot{\sqcup}~p' \eqdef \lambda d.p(d)~\dot{\sqcup}~p'(d)$), which gathers the information obtained in each case.
(The functions $\mathit{zneg}_{xy}$, $\mathit{pos}_x$ and $\mathit{neg}_x$ in Figure~\ref{def-propagators}-IV are given for any variables $x$ and $y$.)

Proving $\alpha$-completeness (necessary to prove the best property) is tedious because it is not preserved under functional composition.
Nonetheless, the following theorem shows $\alpha$-completeness is preserved by join.
\begin{theorem}[Join preserves $\alpha$-completeness~\autorocq{}]
Let $C$ and $A$ be lattices equipped with a Galois connection $C \galois{\alpha}{\gamma} A$, $g \in C \to C$, and $p \in A \to A$ a propagator of the form $p_1\mathbin{\dot{\sqcup}}p_2$ given $p_1,p_2 \in A \to A$ with $\dot{\sqcup}$ the pointwise join on $A$.
Then, $p$ is $\alpha$-complete with respect to $g$ (i.e. $\alpha \circ g \circ \gamma~\dot{\geq}~p$) iff both $p_1$ and $p_2$ are $\alpha$-complete with respect to $g$.
\label{join-preserves-completeness-theorem}
\end{theorem}
\noindent
\begin{proof}
Immediate from the pointwise definition of $\dot{\sqcup}$ and the definition of $\sqcup$ as the least upper bound.
\end{proof}
For example, a propagator $p_1 \in \mathbf{I}\to \mathbf{I}$ can be defined as $p_1(d) \eqdef f(d[z \mapsto d(z) \sqcap [0, \infty]])$ where $f$ is the function dealing with the case $z \geq 0$; similarly a propagator $p_2 \in \mathbf{I}\to \mathbf{I}$ can deal with the case $z \leq 0$.
\citet{giacobazzi2025best} give a relevant study of the best abstract interpretations, and a variant of Theorem~\ref{join-preserves-completeness-theorem} is notably used for the conditional statement.

\begin{theorem}[Best abstraction of divisions~\autorocq{}]\label{div-best}
The following equalities hold:
\begin{displaymath}
\begin{array}{l}
\isem{}{x = \textnormal{fdiv}(y,z)} = \isem{\mathit{best}}{x = \textnormal{fdiv}(y,z)}\\
\isem{}{x = \textnormal{cdiv}(y,z)} = \isem{\mathit{best}}{x = \textnormal{cdiv}(y,z)}\\
\isem{}{x = \textnormal{ediv}(y,z)} = \isem{\mathit{best}}{x = \textnormal{ediv}(y,z)}\\
\isem{}{x = \textnormal{tdiv}(y,z)} = \isem{\mathit{best}}{x = \textnormal{tdiv}(y,z)}
\end{array}
\end{displaymath}
\end{theorem}
\begin{proof}
For $z \neq 0$, $\lfloor y/z \rfloor = \lfloor (-y)/(-z) \rfloor$ and $\lceil y/z \rceil = -\lfloor (-y)/z \rfloor = -\lfloor y/(-z) \rfloor$; moreover, $\textnormal{ediv}$ coincides with $\textnormal{fdiv}$ when $z > 0$ and with $\textnormal{cdiv}$ when $z < 0$; $\textnormal{tdiv}$ coincides with $\textnormal{fdiv}$ when $y$ and $z$ have the same sign and with $\textnormal{cdiv}$ otherwise.
Hence, the relation of each division is the union of relations obtained from $x = \textnormal{fdiv}^+(y,z)$ by negating some variables or restricting their sign, one for each term of the join in Figure~\ref{def-propagators}-V; for instance, $x = \textnormal{fdiv}(y,z) \iff x = \textnormal{fdiv}^+(y,z) \lor x = \textnormal{fdiv}^+(-y,-z)$.
One can show, by Theorem~\ref{fdiv-pos-best}, that each term of the join is the best propagator of the corresponding relation; hence, the join is sound, and $\alpha$-complete by Theorem~\ref{join-preserves-completeness-theorem}.
\end{proof}

\begin{example}
Consider $\isem{}{x = \textnormal{fdiv}(y,z)}$ and let  $d=\{x \mapsto [1,10], y \mapsto [5,5], z \mapsto [-2,2]\}$.
\begin{itemize}
\item The first propagator $\isem{}{x = \textnormal{fdiv}^+(y,z)}$ restricts $z$ to positive values and yields $d_1 = \{x \mapsto [2,5], y \mapsto [5,5], z \mapsto [1,2]\}$.
\item The second propagator
$\mathit{zneg}_{yz} \circ \isem{}{x = \textnormal{fdiv}^+(y,z)} \circ \mathit{zneg}_{yz}$ first negates $y$ and $z$, obtaining $y \in [-5,-5]$ and $z \in [-2,2]$. Then, $\mathit{fden}^+$ starts from $z \in [1, \infty]$ and, since $x_\ell = 1 > 0$, yields $z \leq \lfloor -5/1 \rfloor = -5$, so that the interval of $z$ becomes empty. Hence the result $d_2$ of the second propagator satisfies $\isboti{d_2}$ (although it still maps $x$ to $[1,10]$).
\end{itemize}
The join $d_1 \mathbin{\dot{\sqcup}} d_2 = d_1$ is the best result, as the only solutions in $d$ are $(x,y,z) = (5,5,1)$ and $(2,5,2)$. Note that a componentwise join ignoring that $\isboti{d_2}$ holds would yield $x \in [2,5] \sqcup [1,10] = [1,10]$, losing all the information on $x$.
\end{example}

\textbf{Figure~\ref{def-propagators}-VI (Multiplication propagator).} We propose a new propagator $\isem{2026}{x = y \cdot z}$ for multiplication, defined using the propagators for floor and ceiling division, since, for $z \neq 0$, $x = y \cdot z$ holds iff both $y = \textnormal{cdiv}(x, z)$ and $y = \textnormal{fdiv}(x, z)$ hold~\autorocq{}.
This propagator is an example of a function where the composition of best propagators does not preserve the best property.

\begin{theorem}[Properties of $\isem{2026}{x = y \cdot z}$~\autorocq{}]
The propagator $\isem{2026}{x = y \cdot z}$ is sound, best on assignments, reductive and monotone.
\end{theorem}
\begin{proof}
The first update is sound, as $\mathit{mul}$ computes the smallest interval containing all the products (by \autorocqfake{13}).
The condition $0 \notin d(x) \lor 0 \notin d(z)$ ensures $z \neq 0$ in every solution, so that, by the equivalence above, the division propagators, which are sound by Theorem~\ref{div-best}, remove no solution when updating $y$; otherwise, $x = z = 0$ may hold, and then $y$ is unconstrained.
The same holds symmetrically for $z$; hence, the propagator is sound.
Reductivity and monotonicity follow from those of each update (the division propagators being closure operators by Proposition~\ref{galois-closure-proposition}), as the conditions are preserved when the domains shrink and the updates are reductive.
Finally, it is best on assignments: on a domain function representing a single assignment, the first update yields bottom iff the assignment is not a solution, and otherwise, by soundness and reductivity, the propagator returns it.
\end{proof}

Another propagator for multiplication and its proof of soundness were proposed by~\citet{apt-analysis-2007}.
An adaptation to our formalism and infinite bounds is depicted in Figure~\ref{apt-multiplication-prop}.
$\isem{2007}{x = y \cdot z}$ is also sound, best on assignments, reductive and monotone~\autorocq{}.

\begin{theorem}[Strictly stronger than \citet{apt-analysis-2007}~\autorocq{}]
We have:
\begin{displaymath}
\isem{2026}{x = y \cdot z} \mathbin{\ddot{\sqsubset}} \isem{2007}{x = y \cdot z}
\end{displaymath}
(where, for $p, p' \in \mathbf{I} \to \mathbf{I}$, $p \mathbin{\ddot{\sqsubseteq}} p' \eqdef \forall{d \in \mathbf{I}},~p(d) \mathrel{\dot{\sqsubseteq}} p'(d)$).
\end{theorem}
\begin{proof}
Let $d \in \mathbf{I}$, $d' \eqdef \isem{2026}{x = y \cdot z}d$ and $d'' \eqdef \isem{2007}{x = y \cdot z}d$, and assume that $d'$ is not bottom, the claim being trivial otherwise.
Both propagators start with the same update of $x$, which yields $d''(x)$, since $\isem{2007}{x = y \cdot z}$ then only updates $y$ and $z$.
As the other updates of $\isem{2026}{x = y \cdot z}$ can only shrink the domains, $d'(x) \sqsubseteq d''(x)$.
Consider the update of $y$.
If $0 \in d''(x)$ and $0 \in d(z)$, then $\mathit{mulback}(d''(x), d(z)) = \top$, hence $d''(y) = d(y)$, which includes $d'(y)$.
Otherwise, $\isem{2026}{x = y \cdot z}$ applies the best propagators of $y = \textnormal{cdiv}(x,z)$ and $y = \textnormal{fdiv}(x,z)$.
One can show, by case analysis on the branches of $\mathit{mulback}$, that every solution of $y = \textnormal{cdiv}(x,z)$ in the domain obtained after the first update maps $y$ to a value at least the lower bound of $\mathit{mulback}(d''(x), d(z))$, and every solution of $y = \textnormal{fdiv}(x,z)$ maps $y$ to a value at most its upper bound.
Hence, after the best propagators of these two constraints, the domain of $y$ is included in $d(y) \sqcap \mathit{mulback}(d''(x), d(z)) = d''(y)$.
In both cases, $d''(y)$ includes $d'(y)$, which is not empty, so that $\isem{2007}{x = y \cdot z}$ goes on with the update of $z$.
The update of $z$ is symmetric, with $\mathit{mulback}(d''(x), d''(y))$.
Hence $d'(v) \sqsubseteq d''(v)$ for every variable $v$, that is, $d' \mathrel{\dot{\sqsubseteq}} d''$.
This proves $\isem{2026}{x = y \cdot z} \mathbin{\ddot{\sqsubseteq}} \isem{2007}{x = y \cdot z}$; it remains to give a $d$ such that $\isem{2026}{x = y \cdot z}d \neq \isem{2007}{x = y \cdot z}d$.
For $d = \{x \mapsto [2,2], y \mapsto [-1,1], z \mapsto [-1,2]\}$, $\isem{2026}{x = y \cdot z}$ yields the best result $\{x \mapsto [2,2], y \mapsto [1,1], z \mapsto [2,2]\}$: the best propagator of $y = \textnormal{cdiv}(x,z)$ reduces $z$ to $[2,2]$ and $y$ to $[1,1]$. Instead, $\isem{2007}{x = y \cdot z}$ leaves $d$ unchanged (even when iterated) as $\mathit{mul}$ and both calls to $\mathit{mulback}$ return $[-2,2]$.
\end{proof}

\begin{figure}[t]
  \begin{displaymath}
  \begin{array}{l}
  \mathit{mulback}([a,b],[c,d]) \eqdef \\
  \quad \textbf{if } a > 0 \lor b < 0 \textbf{ then } [c,d] \leftarrow \mathit{neqzero}([c,d]) \\
  \quad \textbf{if } c > 0 \lor d < 0 \textbf{ then }\\
  \qquad [\mathit{min}\{\ceil{\frac{a}{c}}, \ceil{\frac{a}{d}}, \ceil{\frac{b}{c}}, \ceil{\frac{b}{d}}\}, \mathit{max} \{\floor{\frac{a}{c}}, \floor{\frac{a}{d}}, \floor{\frac{b}{c}}, \floor{\frac{b}{d}}\}] \\[0.1cm]
  \quad \textbf{else if } a > 0 \lor b < 0 \textbf{ then}\\
  \qquad [\mathit{min}(a,-b), \mathit{max}(-a, b)] \\
  \quad \textbf{else } \top \\[0.2cm]

  \isem{2007}{x = y \cdot z}d \eqdef \\
  \quad d(x) \leftarrow \mathit{mul}(d(y), d(z)) \\
  \quad d(y) \leftarrow \mathit{mulback}(d(x), d(z)) \\
  \quad d(z) \leftarrow \mathit{mulback}(d(x), d(y)) \\
  \quad \textbf{return } d\\[0.2cm]
  \end{array}
  \end{displaymath}
  \caption{Propagator for multiplication of~\citet{apt-analysis-2007}.}
  \label{apt-multiplication-prop}
\end{figure}

\bibliography{acmart}

\end{document}
