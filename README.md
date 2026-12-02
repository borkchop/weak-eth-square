# The Weak ETH Square

A Lean 4 proof (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1) that four formulations of the weak
Exponential Time Hypothesis are equivalent:

```lean
theorem WeakETHSquare.weakETHSquare :
    (OMA.S_weak_exponential_time_hypothesis.SiteWeakETH ↔ Cslib.Complexity.SH) ∧
      (Cslib.Complexity.SH ↔ Cslib.Complexity.WeakETH) ∧
      (Cslib.Complexity.WeakETH ↔ OAI.Computability.MultitapeWeakETH.WeakETH)
```

## The four formulations

* `SiteWeakETH`: the textbook Weak ETH, as no Mathlib `TM2` machine decides 3-SAT on bitstrings
  within `C · 2^(L^(1-ε))` steps
  ([definition](https://github.com/borkchop/weak-eth-bridge-palomar/blob/567d7c599437e538363c1f6de807ca038f203d83/WeakETHBridge/Defs.lean)).
* `Cslib.Complexity.SH`: the Satisfiability Hypothesis of the MIT Hardness Group
  ([cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/FineGrained/SatisfiabilityHypothesis.lean)).
* `Cslib.Complexity.WeakETH`: no power saving for 3-SAT in the number of variables, on cslib's
  multitape machines
  ([cslib-frontier](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/FineGrained/WeakExponentialTimeHypothesis.lean)).
* `OAI.Computability.MultitapeWeakETH.WeakETH`: OpenAI's multitape Weak ETH, the hypothesis of
  `main_of_weakETH`
  ([openai/math](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MultitapeWeakETH.lean)).

## Axioms

`#print axioms WeakETHSquare.weakETHSquare` reports `[propext, Classical.choice, Quot.sound]`.

## Build

```
lake exe cache get
lake build
```

## Credits

* OpenAI: the multitape Weak ETH definitions.
* Anthropic: the Groundwork / PolyT toolkit (via weak-eth-bridge-palomar).
* The MIT Hardness Group: SH ≡ Weak ETH, formalized in cslib-frontier as `SH_iff_WeakETH`.
* Erik Demaine and the cslib-frontier authors; C. Reitwiessner and M. Doty (the loop of
  `Turing.TM2.isComputable_of_eval`).
* Will Binns: Monteverde's `Finitize.lean` (ported in `WeakETHSquare/Finitize.lean`).
* sturdy4days: review of the site-to-OpenAI bridge (lefttosolve2/open-math-agents#167973).

To our knowledge this is the first machine-checked proof of this equivalence square.

Written with AI assistance (Claude Code), with research support from Grok.

Related: [borkchop/weak-eth-bridge](https://github.com/borkchop/weak-eth-bridge),
[borkchop/weak-eth-bridge-palomar](https://github.com/borkchop/weak-eth-bridge-palomar).

License: Apache-2.0 (see `LICENSE` and `NOTICE`).
