# Lean validation of ‘Periodic approximate equilibria in n-player quitting games’

This repository contains a formalization, in Lean 4, associated with ‘Periodic approximate equilibria in n-player quitting games’. In particular it proves the existence of an ordinary ε-equilibrium in all finite-player quitting games, the period bound in Theorem 1, both parts of the worst-case period in Theorem 2, the corollary on uniformity, the result on patience, and the result on finding an ε-equilibrium in finitely many steps when the private stopping dates are bounded.

For each result in the paper, `STATEMENT_MAP.md` states whether it is proved here or left outside Lean, and if proved gives the corresponding name in the Lean files, or otherwise makes a short remark. There are just two results outside Lean. One is the result on several quitting actions (6.4), since proving this would involve repeating sections 1–3 over simplices. The other is the result on finding an ε-equilibrium in finitely many steps, in the stationary case (6.3), since this requires the rate to be rational, whereas all we can show is existence of some rate.

## What is assumed

Since there is no theory of Brouwer degree in Mathlib, we define a structure `ModTwoDegree n` (in `Sublevel/Degree.lean`) listing the properties of the mod-2 degree used in section 3: the existence of a zero, normalization, homotopy invariance, additivity with excision (that is, properties 1–4 in the paper), as well as dependence only on the values on the closure. All results requiring a degree then take an argument `deg` of this type. The usual Brouwer degree, reduced mod 2, on subsets of ℝⁿ, has all these properties (Theorems 1.1 and 1.2 of Deimling, *Nonlinear Functional Analysis*, 1985), although we do not check this. The stationary case of Theorem 1, the lower bound in Theorem 2 and the result on patience do not require any degree.

The second point outside Lean is a modelling step. At any time before absorption, there is only one possible history, namely that all players have continued. So one may think of a behavioural strategy as simply a sequence of probabilities of quitting, and this is the definition adopted in `Sublevel/Game.lean`. If a player randomizes privately, the player receives some convex combination of the payoffs corresponding to various sequences of probabilities of quitting. Since `IsEpsEq` quantifies over all sequences in [0,1]^ℕ, this includes all possible behavioural deviations, including never quitting.

## Contents

- `Game.lean` contains definitions of games, payoffs, profiles, deviations and `IsEpsEq`, and proves the main existence results, `exists_eps_eq` and `exists_eps_eq_bounded` (that is, the first two assertions of Theorem 1).
- The files under `Semantics/` correspond to section 1. They prove normalization, equation (1) when a date is prepended, and define and prove various properties of the closure K of payoff pairs and the floors, including inequality (2).
- `OneDate.lean` and files under `Concrete/` correspond to section 2. They define the one-date game and associated box and error function L, prove inequality (3), that L decreases strictly at each active Nash step, the estimate on the boundary, and that the projected Nash map has total degree 1.
- `Degree.lean`, files under `Topology/`, `Core.lean` and `Main.lean` correspond to section 3. They define the degree interface, and prove results on the degree of sets of isolated roots, Lemma S, on the components of strict sublevels, Lemma A, and reach a contradiction in `no_positive_minimum`.
- Files under `Period/` correspond to sections 1.1, 1.2 and 4 to 6.3. They define private dates (`Dates`, `Bridge`), the exact stationary equilibrium (`Stationary`), ways of merging dates at cost 2nW/k (`Merge`) and 8W/k (`Merge16`) and define B_n (`MergeBn`), prove results on repeating profiles so that all dates are reachable (`Periodic`, `Perturb`), and hence prove Theorem 1 and the upper bound in Theorem 2 (`Main`), and the lower bound in Theorem 2 (`LowerAux`, `Lower`), and results on evaluations and uniformity (`Eval`, `Uniform`), patience (`Patience`) and finding an ε-equilibrium in finitely many steps (`Search`).

## Paper

The directory `paper/` contains the .tex file for the paper and a compiled version, `paper/n_player_periodic_equilibria.pdf`. The bibliography is included in the .tex file. Running `paper/build.sh` will compile the paper using xelatex and biber (from a suitable installation of TeX Live including latexmk, and the STIX Two and TeX Gyre fonts), placing the output in `paper/build/` and copying the .pdf back to `paper/`.

## Trust

Subject to the two exceptions mentioned above, all results relied on are either verified by the Lean kernel, or taken from Mathlib. In particular there are no `sorry`, `admit`, `axiom` or `native_decide`. Running `scripts/check_axioms.lean` checks all theorems defined in any of the `Sublevel` modules, prints out which axioms are used to prove the main theorems, and fails if any of these theorems depends on axioms other than `propext`, `Classical.choice` and `Quot.sound`.

```sh
scripts/build.sh && scripts/check.sh axioms scripts/check_axioms.lean
```

## Toolchain and build

All this refers to Lean and Mathlib version `v4.33.0-rc1`. Assuming elan is installed and configured appropriately:

```sh
cd n_player_quitting_games_lean
lake exe cache get        # Mathlib oleans
scripts/build.sh          # one module at a time, under the guard
```

All builds are done via `scripts/guard.sh`, which ensures various limits are not exceeded, in particular that the total RSS of all descendant processes does not exceed 10 GiB (or the value of `GUARD_CAP_GIB`) and that a maximum running time is respected. It writes standard output, standard error and a one-line closing summary to `logs/NAME.out`, `logs/NAME.err` and `logs/NAME.closure` respectively. Of course a simple `lake build` would build as many independent modules concurrently as possible. However, elaborating the top level module requires around 6 GiB, so `scripts/build.sh` builds each module in turn, and no second build should be started while one is running.

## License

Copyright 2026.  Licensed under the Apache License 2.0, the license applying to Lean 4 and Mathlib. See `LICENSE`.
