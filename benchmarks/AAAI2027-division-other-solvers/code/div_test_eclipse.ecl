% file: div_test_eclipse.ecl
% :- lib(ic).
:- lib(gfd).
% :- lib(ic_search).

%% ---------- Small helpers (intervals as XL-XU) ----------

interval_bot(bot).

interval_leq(XL-XU, YL-YU) :-
    YL =< XL,
    XU =< YU.

interval_eq(A, A).

interval_is_singleton(L-U) :-
    L =:= U.

interval_is_bot(bot).

fmt_interval(bot, "bot") :- !.
fmt_interval(L-U, S) :-
    sprintf(S, "[%d,%d]", [L, U]).

%% ---------- Concrete propagation (brute force hull, no findall) ----------

holds(A, B, C) :-
    C =\= 0,
    A =:= B / C.

concrete_propagation(XL, XU, YL, YU, ZL, ZU, CX, CY, CZ) :-
    concrete_loop_x(XL, XU, YL, YU, ZL, ZU, bot, bot, bot, CX, CY, CZ).

concrete_loop_x(X, XU, _, _, _, _, CX, CY, CZ, CX, CY, CZ) :-
    X > XU,
    !.
concrete_loop_x(X, XU, YL, YU, ZL, ZU, CX0, CY0, CZ0, CX, CY, CZ) :-
    concrete_loop_y(YL, YU, X, ZL, ZU, CX0, CY0, CZ0, CX1, CY1, CZ1),
    X1 is X + 1,
    concrete_loop_x(X1, XU, YL, YU, ZL, ZU, CX1, CY1, CZ1, CX, CY, CZ).

concrete_loop_y(Y, YU, _, _, _, CX, CY, CZ, CX, CY, CZ) :-
    Y > YU,
    !.
concrete_loop_y(Y, YU, X, ZL, ZU, CX0, CY0, CZ0, CX, CY, CZ) :-
    concrete_loop_z(ZL, ZU, X, Y, CX0, CY0, CZ0, CX1, CY1, CZ1),
    Y1 is Y + 1,
    concrete_loop_y(Y1, YU, X, ZL, ZU, CX1, CY1, CZ1, CX, CY, CZ).

concrete_loop_z(Z, ZU, _, _, CX, CY, CZ, CX, CY, CZ) :-
    Z > ZU,
    !.
concrete_loop_z(Z, ZU, X, Y, CX0, CY0, CZ0, CX, CY, CZ) :-
    ( holds(X, Y, Z) ->
        join_interval(CX0, X, CX1),
        join_interval(CY0, Y, CY1),
        join_interval(CZ0, Z, CZ1)
    ;
        CX1 = CX0,
        CY1 = CY0,
        CZ1 = CZ0
    ),
    Z1 is Z + 1,
    concrete_loop_z(Z1, ZU, X, Y, CX1, CY1, CZ1, CX, CY, CZ).

join_interval(bot, V, V-V) :- !.
join_interval(L-U, V, L1-U1) :-
    L1 is min(L, V),
    U1 is max(U, V).

%% ---------- Abstract propagation via IC (no labeling) ----------

propagate_div(XL, XU, YL, YU, ZL, ZU, X2, Y2, Z2) :-
    ( X :: XL..XU,
      Y :: YL..YU,
      Z :: ZL..ZU,
      Z #\= 0,
      X #= Y / Z
    ->
      bounds(X, X2),
      bounds(Y, Y2),
      bounds(Z, Z2)
    ;
      X2 = bot, Y2 = bot, Z2 = bot
    ).

bounds(V, L-U) :-
    get_bounds(V, L, U).

is_bot_constraints(XL, XU, YL, YU, ZL, ZU) :-
    X :: XL..XU,
    Y :: YL..YU,
    Z :: ZL..ZU,
    Z #\= 0,
    X #= Y / Z,
    \+ search([X,Y,Z], 0, input_order, indomain, complete, []).


%% ---------- propagate/7 : compare concrete vs abstract ----------

propagate(XL, XU, YL, YU, ZL, ZU, NotBest) :-
    % Concrete hull
    concrete_propagation(XL, XU, YL, YU, ZL, ZU, CX, CY, CZ),

    % Abstract hull (IC propagation)
    propagate_div(XL, XU, YL, YU, ZL, ZU, AX, AY, AZ),

    ConcreteBot = ( interval_is_bot(CX) ; interval_is_bot(CY) ; interval_is_bot(CZ) ),
    AbstractBot = ( interval_is_bot(AX) ; interval_is_bot(AY) ; interval_is_bot(AZ) ),

    ( AbstractBot, ConcreteBot ->
        NotBest = 0
    ;
        % Soundness check: concrete hull must be subset of abstract hull
        ( (ConcreteBot -> true ; interval_leq(CX, AX)),
          (ConcreteBot -> true ; interval_leq(CY, AY)),
          (ConcreteBot -> true ; interval_leq(CZ, AZ))
        ->
            true
        ;
            printf("Unsound propagator for x=%w y=%w z=%w%n", [XL-XU, YL-YU, ZL-ZU]),
            fmt_interval(CX, SCX), fmt_interval(CY, SCY), fmt_interval(CZ, SCZ),
            fmt_interval(AX, SAX), fmt_interval(AY, SAY), fmt_interval(AZ, SAZ),
            printf("  Concrete x=%s y=%s z=%s%n", [SCX, SCY, SCZ]),
            printf("  Abstract x=%s y=%s z=%s%n", [SAX, SAY, SAZ]),
            throw(unsound)
        ),
        % Bestness check (same hull?)
        ( interval_eq(CX, AX), interval_eq(CY, AY), interval_eq(CZ, AZ) ->
            NotBest = 0
        ;
            % If abstract is singleton triple, it should be complete there
            ( interval_is_singleton(AX),
              interval_is_singleton(AY),
              interval_is_singleton(AZ)
            ->
                printf("Incomplete propagator on singleton for x=%w y=%w z=%w%n",
                       [XL-XU, YL-YU, ZL-ZU]),
                throw(incomplete_singleton)
            ;
                NotBest = 1
            )
        )
    ).

%% ---------- main test loop (like your C++ main) ----------

run :-
    Xmin = -15, Xmax = 15,
    Ymin = -15, Ymax = 15,
    Zmin = -15, Zmax = 15,
    run_all(Xmin, Xmax, Ymin, Ymax, Zmin, Zmax, NotBest, Total),
    printf("Sound and complete on singleton. Not the best on %d examples for %d tested.%n",
           [NotBest, Total]).

run_all(Xmin, Xmax, Ymin, Ymax, Zmin, Zmax, NotBest, Total) :-
    loop_xl(Xmin, Xmax, Ymin, Ymax, Zmin, Zmax, 0, 0, NotBest, Total).

loop_xl(XL, Xmax, _, _, _, _, NB, T, NB, T) :-
    XL > Xmax,
    % XL > 10,
    printf("[xl] Sound and complete on singleton. Not the best on %d examples for %d tested.%n",
           [NB, T]),
    !.
loop_xl(XL, Xmax, Ymin, Ymax, Zmin, Zmax, NB0, T0, NB, T) :-
    loop_xu(XL, XL, Xmax, Ymin, Ymax, Zmin, Zmax, NB0, T0, NB1, T1),
    XL1 is XL + 1,
    loop_xl(XL1, Xmax, Ymin, Ymax, Zmin, Zmax, NB1, T1, NB, T).

loop_xu(_, XU, Xmax, _, _, _, _, NB, T, NB, T) :-
    XU > Xmax,
    !.
loop_xu(XL, XU, Xmax, Ymin, Ymax, Zmin, Zmax, NB0, T0, NB, T) :-
    loop_yl(XL, XU, Ymin, Ymax, Zmin, Zmax, NB0, T0, NB1, T1),
    XU1 is XU + 1,
    garbage_collect,
    printf("[xu] Sound and complete on singleton. Not the best on %d examples for %d tested.%n",
           [NB1, T1]),
    loop_xu(XL, XU1, Xmax, Ymin, Ymax, Zmin, Zmax, NB1, T1, NB, T).

loop_yl(_, _, YL, Ymax, _, _, NB, T, NB, T) :-
    YL > Ymax,
    !.
loop_yl(XL, XU, YL, Ymax, Zmin, Zmax, NB0, T0, NB, T) :-
    loop_yu(XL, XU, YL, YL, Ymax, Zmin, Zmax, NB0, T0, NB1, T1),
    YL1 is YL + 1,
    loop_yl(XL, XU, YL1, Ymax, Zmin, Zmax, NB1, T1, NB, T).

loop_yu(_, _, _, YU, Ymax, _, _, NB, T, NB, T) :-
    YU > Ymax,
    !.
loop_yu(XL, XU, YL, YU, Ymax, Zmin, Zmax, NB0, T0, NB, T) :-
    loop_zl(XL, XU, YL, YU, Zmin, Zmax, NB0, T0, NB1, T1),
    YU1 is YU + 1,
    loop_yu(XL, XU, YL, YU1, Ymax, Zmin, Zmax, NB1, T1, NB, T).

loop_zl(_, _, _, _, ZL, Zmax, NB, T, NB, T) :-
    ZL > Zmax,
    !.
loop_zl(XL, XU, YL, YU, ZL, Zmax, NB0, T0, NB, T) :-
    loop_zu(XL, XU, YL, YU, ZL, ZL, Zmax, NB0, T0, NB1, T1),
    ZL1 is ZL + 1,
    loop_zl(XL, XU, YL, YU, ZL1, Zmax, NB1, T1, NB, T).

loop_zu(_, _, _, _, _, ZU, Zmax, NB, T, NB, T) :-
    ZU > Zmax,
    !.
loop_zu(XL, XU, YL, YU, ZL, ZU, Zmax, NB0, T0, NB, T) :-
    propagate(XL, XU, YL, YU, ZL, ZU, R),
    NB1 is NB0 + R,
    T1 is T0 + 1,
    ZU1 is ZU + 1,
    loop_zu(XL, XU, YL, YU, ZL, ZU1, Zmax, NB1, T1, NB, T).
