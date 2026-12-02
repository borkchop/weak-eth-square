/-
Copyright (c) 2026 Daniel M. Borkhus. Licensed under the Apache License, Version 2.0 (see LICENSE).

Third-party material keeps its own notices: the OpenAI definitions and the site-to-OpenAI bridge
are imported from borkchop/weak-eth-bridge-palomar; `WeakETHSquare/Finitize.lean` is ported from
Monteverde (Will Binns, Apache-2.0); see NOTICE.
-/
module

public import Mathlib
public import WeakETHBridge.C2c
public import WeakETHSquare.Finitize
public import CslibFrontier.Computability.Complexity.FineGrained.WeakExponentialTimeHypothesis
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.ENPLinearSize
public import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
public import CslibFrontier.Computability.Machines.Turing.TM2.Simulation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Foundations.Data.List.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import all Batteries.Data.List.Basic

@[expose] public section

/-!
# The Weak ETH Square

`WeakETHSquare.weakETHSquare : (SiteWeakETH ↔ SH) ∧ (SH ↔ Cslib.WeakETH) ∧ (Cslib.WeakETH ↔ OAI.WeakETH)`.

## Credits

* OpenAI: the multitape `WeakETH` definitions (openai/math@3344da5, Apache-2.0), imported via
  `WeakETHBridge.Defs`.
* Daniel Borkhus: borkchop/weak-eth-bridge-palomar@567d7c5 (site-to-OpenAI bridge
  `WeakETHBridge.C2c`, `WeakETHBridge.Sim`), and the chunking lemmas `chunkL` … `toChunks_eq`
  reused below.
* Anthropic: the `Groundwork` / PolyT toolkit (anthropics/formal-math@487d559, Apache-2.0),
  vendored in the Palomar bridge.
* The MIT Hardness Group: SH ≡ Weak ETH ("ETH is Dead, Long Live SH"), formalized in
  cslib-frontier as `Cslib.Complexity.SH_iff_WeakETH`.
* Erik Demaine and the cslib-frontier authors: cslib-frontier (the TM2 simulation, the
  poly-time calculus, fine-grained hypotheses); C. Reitwiessner and M. Doty for the loop of
  `Turing.TM2.isComputable_of_eval`, reused in the general-clock bridge.
* Will Binns: Monteverde's `Finitize.lean` (wbnns/monteverde@3fcade91, Apache-2.0), ported
  below; cf. cslib-frontier issue #7942.
* sturdy4days: review of the site-to-OpenAI bridge (lefttosolve2/open-math-agents#167973).

To our knowledge this is the first machine-checked proof of this equivalence square.
-/
/-!
# Mathlib stack machines in cslib time, with a general clock

`Turing.TM2ComputableInPolyTime.computableInPolyTime` transfers Mathlib TM2 computations to cslib
only for polynomial clocks, because it counts the steps in unary. Here the clock `T a` is any
function of the instance, not necessarily computable: a TM2 run that halts within `T a` steps is
simulated by a binary multi-tape machine within time and space polynomial in `T a + |encIn a|`.

The simulation repeats cslib's one-step simulation `Turing.TM2.stepTotal_polyTime` until the
configuration halts (`Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile`), exactly
as in `Turing.TM2.isComputable_of_eval` (C. Reitwiessner, M. Doty), keeping the time bound.
Configurations stay of size `O(|input| + T)` by `Turing.TM2.iterate_stepTotal_stack_le` and
`Turing.TM2.length_encCfg_le`.

## Main results

* `Turing.TM2.computableInTimeAndSpace_of_outputsInTime`: the general-clock bridge.
* `Turing.TM2.computableInTimeO_of_outputsInTime`: the same in `Cslib.Complexity.ComputableInTimeO`.
* `Turing.TM2.computableInTimeO_bool_of_outputsInTime`: Boolean answers written as one symbol.
-/

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

namespace Turing.TM2

open MultiTapeTM ComputableInPolyTime StateTransition

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {M : Λ → Stmt Γ Λ σ}

/-- One round of the native loop: advance an unhalted configuration, and stop after a halted
one. (A copy of the private `round` of `TM2.Computable`.) -/
def roundGC (M : Λ → Stmt Γ Λ σ) (o : Option (Cfg Γ Λ σ)) : Option (Cfg Γ Λ σ) :=
  o.elim none fun c => if c.l.isSome then some (stepTotal M c) else none

theorem roundGC_polyTime [Fintype K] [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)] :
    ComputableInPolyTime (roundGC M) (encOption encCfg) (encOption encCfg) := by
  refine optionElimWithInput (body := fun _ c => if c.l.isSome then some (stepTotal M c) else none)
    id' (const none) ?_
  have hc := snd (encOption (encCfg (Γ := Γ) (Λ := Λ) (σ := σ))) (encCfg (Γ := Γ) (Λ := Λ) (σ := σ))
  exact ite' (encC := encBool) ((of_finite Option.isSome).comp (cfg_label.comp hc))
    ((optionSome encCfg).comp ((stepTotal_polyTime M).comp hc)) (const none)

theorem iterate_roundGC {a : Cfg Γ Λ σ} {T : ℕ}
    (hlt : ∀ n < T, ((stepTotal M)^[n] a).l.isSome) :
    ∀ n ≤ T, (roundGC M)^[n] (some a) = some ((stepTotal M)^[n] a) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    simp [roundGC, hlt n (by omega)]

/-- An exact partial run of `s` steps passes only through unhalted configurations, and agrees
with the padded total run. -/
theorem iterate_stepTotal_of_bind (tm : FinTM2) {a b : Cfg tm.Γ tm.Λ tm.σ} {s : ℕ}
    (h : (flip bind (step tm.m))^[s] (some a) = some b) :
    (stepTotal tm.m)^[s] a = b ∧ ∀ n < s, ((stepTotal tm.m)^[n] a).l.isSome := by
  induction s generalizing a with
  | zero => exact ⟨Option.some.inj h, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h
    cases hs : step tm.m a with
    | none =>
      have hnone : ∀ m, (flip bind (step tm.m))^[m] (none : Option (Cfg tm.Γ tm.Λ tm.σ)) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [show flip bind (step tm.m) (some a) = step tm.m a from rfl, hs, hnone] at h
      exact absurd h (by simp)
    | some a' =>
      rw [show flip bind (step tm.m) (some a) = step tm.m a from rfl, hs] at h
      obtain ⟨h1, h2⟩ := ih h
      have hstep : stepTotal tm.m a = a' := by
        rw [stepTotal_of_step, hs, Option.getD_some]
      have hl : a.l.isSome := by
        rcases a with ⟨_ | _, _, _⟩
        · simp [step] at hs
        · rfl
      refine ⟨by rw [Function.iterate_succ_apply, hstep, h1], fun n hn => ?_⟩
      cases n with
      | zero => exact hl
      | succ n => rw [Function.iterate_succ_apply, hstep]; exact h2 n (by omega)

/-- **General-clock bridge.** A Mathlib `FinTM2` with finite stack alphabets, started on a word
computed in polynomial time from the instance and halting within `T a` steps with an output stack
that a polynomial-time `read` turns into `encOut (f a)`, gives a cslib binary multi-tape machine
computing `f` within time and space polynomial in `T a + |encIn a|`. The clock `T` need not be
computable. -/
theorem computableInTimeAndSpace_of_outputsInTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    {inp : α → List (tm.Γ tm.k₀)} {read : List (tm.Γ tm.k₁) → List Bool}
    (hinp : ComputableInPolyTime inp encIn (encList (encFinite (tm.Γ tm.k₀))))
    (hread : ComputableInPolyTime read (encList (encFinite (tm.Γ tm.k₁))) encBits)
    (T : α → ℕ)
    (h : ∀ a, ∃ out, read out = encOut (f a) ∧
      Nonempty (TM2OutputsInTime tm (inp a) (some out) (T a))) :
    ∃ c d : ℕ, ComputableInTimeAndSpace f encIn encOut
      (fun a => c * (T a + (encIn a).length + 1) ^ d)
      (fun a => c * (T a + (encIn a).length + 1) ^ d) := by
  choose out hout hev using h
  let ev := fun a => (hev a).some
  have hrun (a : α) := iterate_stepTotal_of_bind tm (b := haltList tm (out a))
    (by exact (ev a).evals_in_steps)
  -- the start, the loop and the read-out
  let start : α → Cfg tm.Γ tm.Λ tm.σ := fun a => initList tm (inp a)
  have hstart : ComputableInPolyTime start encIn encCfg := (initList_polyTime tm).comp hinp
  let fin : Option (Cfg tm.Γ tm.Λ tm.σ) → List Bool := fun o => (o.map fun c : Cfg tm.Γ tm.Λ tm.σ => read (c.stk tm.k₁)).getD []
  have hfin : ComputableInPolyTime fin (encOption encCfg) encBits :=
    optionGetDWithInput (optionMapWithInput (f := fun (_ : Option (Cfg tm.Γ tm.Λ tm.σ)) (c : Cfg tm.Γ tm.Λ tm.σ) => read (c.stk tm.k₁)) id'
      ((hread.comp ((dpi_apply (fun k => encList (encFinite (tm.Γ k))) tm.k₁).comp
        cfg_stacks)).comp (snd _ _))) (const [])
  -- size bounds
  obtain ⟨Cs, hCs⟩ := stepTotal_stack_bound tm.m
  obtain ⟨A, hA⟩ := length_encCfg_le (Γ := tm.Γ) (Λ := tm.Λ) (σ := tm.σ)
  obtain ⟨P, j, hP⟩ := (polyBounded_length hinp).exists_le
  have hiter (a : α) := iterate_roundGC (M := tm.m) (hrun a).2
  have hhalt (a : α) : ((stepTotal tm.m)^[(ev a).steps] (initList tm (inp a))).l = none := by
    rw [(hrun a).1]; rfl
  have hlen (a : α) : ∀ n ≤ (ev a).steps,
      (encOption encCfg ((roundGC tm.m)^[n] (some (start a)))).length ≤
        A * ((encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1) + 1 := by
    intro n hn
    rw [hiter a n hn, encOption_some, List.length_cons]
    have hstk := fun k => (iterate_stepTotal_stack_le tm hCs (inp a) n k).trans
      (Nat.add_le_add (length_le_length_encList (encFinite (tm.Γ tm.k₀)) (inp a))
        (Nat.mul_le_mul_left Cs (hn.trans (ev a).steps_le_m)))
    have := hA _ _ hstk
    omega
  obtain ⟨c, d, hc⟩ := exists_computableInTimeAndSpace_iterateWhile
    (init := fun a => some (start a)) (step := roundGC tm.m) (fin := fin)
    ((optionSome encCfg).comp hstart) roundGC_polyTime hfin (r := fun a => (ev a).steps)
    (l := fun a => A * ((encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1) + 1)
    hlen
    (fun a n hn => by rw [hiter a (n + 1) hn]; simp)
    (fun a => by
      rw [Function.iterate_succ_apply', hiter a _ le_rfl]
      simp [roundGC, hhalt a])
  have hval (a : α) : fin ((roundGC tm.m)^[(ev a).steps] (some (start a))) = encOut (f a) := by
    rw [hiter a _ le_rfl, (hrun a).1]
    simp [fin, haltList, hout a]
  have hf : ComputableInTimeAndSpace f encIn encOut
      (fun a => c * ((ev a).steps + 1) *
        (A * ((encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1) + 1 +
          (encIn a).length + 1) ^ d)
      (fun a => c * (A * ((encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1) + 1 +
          (encIn a).length + 1) ^ d) := by
    obtain ⟨k, State, hState, M', hM⟩ := hc
    exact ⟨k, State, hState, M', fun a => by simpa [hval a] using hM a⟩
  -- polynomial bounds in `X = T a + |encIn a| + 1`
  let B := A * P + A * Cs + A + 2
  have key (a : α) :
      A * ((encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1) + 1 +
        (encIn a).length + 1 ≤ B * (T a + (encIn a).length + 1) ^ (j + 1) := by
    set X := T a + (encIn a).length + 1 with hXdef
    set Y := X ^ (j + 1)
    have hX1 : 1 ≤ X := by omega
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hX1
    have hXY : X ≤ Y := by
      simpa using Nat.pow_le_pow_right hX1 (Nat.succ_le_succ (Nat.zero_le j))
    have hjY : X ^ j ≤ Y := Nat.pow_le_pow_right hX1 (Nat.le_succ j)
    have hL : (encList (encFinite (tm.Γ tm.k₀)) (inp a)).length ≤ P * Y :=
      (hP a).trans (Nat.mul_le_mul_left P ((Nat.pow_le_pow_left (by omega) j).trans hjY))
    have hCT : Cs * T a ≤ Cs * Y := Nat.mul_le_mul_left Cs (by omega)
    have hA' : A * ((encList (encFinite (tm.Γ tm.k₀)) (inp a)).length + Cs * T a + 1) ≤
        A * (P * Y + Cs * Y + Y) := Nat.mul_le_mul_left A (by omega)
    have hn : (encIn a).length + 1 ≤ Y := by omega
    calc _ ≤ A * (P * Y + Cs * Y + Y) + Y + Y := by omega
      _ = B * Y := by simp only [B]; ring
  refine ⟨c * B ^ d, (j + 1) * d + 1, ComputableInTimeAndSpace.mono hf (fun a => ?_) (fun a => ?_)⟩
  · set X := T a + (encIn a).length + 1
    have hpow := Nat.pow_le_pow_left (key a) d
    have hs : (ev a).steps + 1 ≤ X := by have := (ev a).steps_le_m; omega
    calc c * ((ev a).steps + 1) * _ ≤ c * X * (B * X ^ (j + 1)) ^ d :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hs) hpow
      _ = c * B ^ d * X ^ ((j + 1) * d + 1) := by rw [mul_pow, ← pow_mul]; ring
  · set X := T a + (encIn a).length + 1
    have hpow := Nat.pow_le_pow_left (key a) d
    have hX1 : 1 ≤ X := by omega
    calc c * _ ≤ c * (B * X ^ (j + 1)) ^ d := Nat.mul_le_mul_left c hpow
      _ = c * B ^ d * X ^ ((j + 1) * d) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ c * B ^ d * X ^ ((j + 1) * d + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (Nat.le_succ _))

/-- **General-clock bridge, `ComputableInTimeO` form.** -/
theorem computableInTimeO_of_outputsInTime (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    {inp : α → List (tm.Γ tm.k₀)} {read : List (tm.Γ tm.k₁) → List Bool}
    (hinp : ComputableInPolyTime inp encIn (encList (encFinite (tm.Γ tm.k₀))))
    (hread : ComputableInPolyTime read (encList (encFinite (tm.Γ tm.k₁))) encBits)
    (T : α → ℕ)
    (h : ∀ a, ∃ out, read out = encOut (f a) ∧
      Nonempty (TM2OutputsInTime tm (inp a) (some out) (T a))) :
    ∃ k : ℕ, Cslib.Complexity.ComputableInTimeO f encIn encOut
      fun a => ((T a + (encIn a).length + 1 : ℕ) : ℝ) ^ k := by
  obtain ⟨c, d, hc⟩ := computableInTimeAndSpace_of_outputsInTime tm hinp hread T h
  refine ⟨d, c, _, _, fun a => ?_, hc⟩
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

/-- **General-clock bridge for Boolean answers.** A `FinTM2` that reads the bits of `enc a` through
`ein` and halts within `T a` steps with the single output symbol `eout (g a)` gives a cslib
computation of `g` within a polynomial of `T a + |enc a|`. -/
theorem computableInTimeO_bool_of_outputsInTime {α : Type} (enc : α ↪ List Bool)
    (tm : FinTM2) [∀ k, Finite (tm.Γ k)]
    (ein : Bool → tm.Γ tm.k₀) (eout : Bool → tm.Γ tm.k₁) (heout : Function.Injective eout)
    (g : α → Bool) (T : α → ℕ)
    (h : ∀ a, Nonempty (TM2OutputsInTime tm ((enc a).map ein) (some [eout (g a)]) (T a))) :
    ∃ k : ℕ, Cslib.Complexity.ComputableInTimeO g enc encBool
      fun a => ((T a + (enc a).length + 1 : ℕ) : ℝ) ^ k := by
  classical
  let dec : tm.Γ tm.k₁ → Bool := fun x => decide (x = eout true)
  have hinp : ComputableInPolyTime (fun a => (enc a).map ein) enc
      (encList (encFinite (tm.Γ tm.k₀))) :=
    (map (of_finite ein (encIn := encBool))).comp
      (bitsToList.comp (of_eq (encOut := encBits) fun _ => rfl))
  have hread : ComputableInPolyTime (fun o => o.map dec) (encList (encFinite (tm.Γ tm.k₁)))
      encBits := listToBits.comp (map (of_finite dec (encOut := encBool)))
  refine computableInTimeO_of_outputsInTime tm hinp hread T fun a => ⟨[eout (g a)], ?_, h a⟩
  have : dec (eout (g a)) = g a := by
    cases hg : g a
    · simp only [dec, decide_eq_false_iff_not]
      exact fun he => Bool.false_ne_true (heout he)
    · simp [dec]
  simp [this]

end Turing.TM2
/-!
The OpenAI definitions (openai/math@3344da5, lines 19-175), the site's statement and
`WeakETHBridge.Sim` are imported from borkchop/weak-eth-bridge-palomar@567d7c5
(`WeakETHBridge.Defs`, `WeakETHBridge.Sim`), so they are the same declarations that the
site-to-OpenAI bridge `WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional` uses.
-/


/-! ## Edge 1: `cslib_imp_oai`, by contrapositive

An OpenAI power-saving decider gives a cslib power-saving decider for `KSAT 3`:
1. `Inst`: OpenAI's width-≤3 instances, encoded by `encodeCNF`.
2. `oai_sim` (**new infrastructure**): an OpenAI `FiniteMultiTapeMachine` that halts within `T`
   steps is simulated by a cslib binary multitape machine within `(T + n + 1) ^ k` steps.
3. `oai_powerExp`: hence OpenAI satisfiability is in `DecidableInPowerExpTime … (1 - η)`.
4. `reduce`: rename occurring variables of a cslib formula to `Fin numVars`; wide formulas go to
   a fixed unsatisfiable instance. `reduce_polyTime` (**new infrastructure**) is a poly-time
   re-encoding `encCNF → encodeCNF`.
5. `DecidableInPowerExpTime.of_polyTime_reduction` with blowup exponent `b = 1`. -/

namespace WeakETHSquare.CslibImpOAI

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT
open OAI.Computability.MultitapeWeakETH

/-! ### OpenAI instances -/

/-- OpenAI's instances: a variable count `v` and a width-≤3 formula over `Fin v`. -/
abbrev Inst : Type := Σ v : ℕ, {F : SAT.CNF (Fin v) // SAT.WidthAtMost 3 F}

/-! #### Injectivity of OpenAI's encoding -/

theorem encodeNat_append_inj {n m : ℕ} {l l' : List Bool}
    (h : Encoding.encodeNat n ++ l = Encoding.encodeNat m ++ l') : n = m ∧ l = l' := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa [Encoding.encodeNat] using h
    | succ m => simp [Encoding.encodeNat, List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [Encoding.encodeNat, List.replicate_succ] at h
    | succ m =>
      simp only [Encoding.encodeNat, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

theorem frame_append_inj {b b' l l' : List Bool}
    (h : Encoding.frame b ++ l = Encoding.frame b' ++ l') : b = b' ∧ l = l' := by
  induction b generalizing b' with
  | nil =>
    cases b' with
    | nil => simpa [Encoding.frame] using h
    | cons x b' => simp [Encoding.frame] at h
  | cons x b ih =>
    cases b' with
    | nil => simp [Encoding.frame] at h
    | cons y b' =>
      simp only [Encoding.frame, List.foldr_cons, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

theorem encodeList_injective {α : Type} {enc : α → List Bool} (henc : Function.Injective enc) :
    Function.Injective (Encoding.encodeList enc) := by
  intro l
  induction l with
  | nil => intro l' h; cases l' <;> simp_all [Encoding.encodeList]
  | cons a as ih =>
    intro l' h
    cases l' with
    | nil => simp [Encoding.encodeList] at h
    | cons b bs =>
      simp only [Encoding.encodeList, List.cons.injEq, true_and] at h
      obtain ⟨hab, hrest⟩ := frame_append_inj h
      rw [henc hab, ih hrest]

theorem literalCode_injective {n : ℕ} :
    Function.Injective (Encoding.literalCode : SAT.Literal (Fin n) → ℕ) := by
  rintro ⟨⟨x, hx⟩, b⟩ ⟨⟨y, hy⟩, c⟩ h
  simp only [SAT.Literal.mk.injEq, Fin.mk.injEq]
  cases b <;> cases c <;>
    simp [Encoding.literalCode] at h ⊢ <;> omega

theorem sort_injective {β : Type} [LinearOrder β] [DecidableEq β] :
    Function.Injective fun s : Finset β => s.sort (· ≤ ·) := by
  intro s t h
  rw [← Finset.sort_toFinset s (· ≤ ·), ← Finset.sort_toFinset t (· ≤ ·)]
  exact congrArg List.toFinset h

theorem clauseNumbers_injective {n : ℕ} :
    Function.Injective (Encoding.clauseNumbers : SAT.Clause (Fin n) → List ℕ) :=
  fun _ _ h => Finset.image_injective literalCode_injective (sort_injective h)

theorem cnfNumbers_injective {n : ℕ} :
    Function.Injective (Encoding.cnfNumbers : SAT.CNF (Fin n) → List (List ℕ)) :=
  fun _ _ h => Finset.image_injective clauseNumbers_injective (sort_injective h)

/-- `encodeCNF` is injective on `Inst` (the unary header fixes `v`; sorted code lists fix `F`). -/
theorem encodeCNF_injective : Function.Injective fun x : Inst => Encoding.encodeCNF x.2.1 := by
  rintro ⟨v, F, hF⟩ ⟨w, G, hG⟩ h
  obtain ⟨rfl, h⟩ := encodeNat_append_inj h
  have hFG : F = G := cnfNumbers_injective
    (encodeList_injective (encodeList_injective (fun a b h =>
      (encodeNat_append_inj (l := []) (l' := []) (by simpa using h)).1)) h)
  subst hFG
  rfl

/-- OpenAI's encoding of instances. -/
def Inst.enc : Inst ↪ List Bool := ⟨fun x => Encoding.encodeCNF x.2.1, encodeCNF_injective⟩

/-- The satisfiable instances. -/
def InstSAT : Set Inst := {x | SAT.Satisfiable x.2.1}

/-! ### Simulation of OpenAI machines (new infrastructure) -/

/-- **Step (a): OpenAI machine → Mathlib `FinTM2`, linear overhead.** This is
`WeakETHBridge.Sim.simulate` (borkchop/weak-eth-bridge@676307b, proved there on Lean v4.33.1 and
v4.34.1); here it only needs porting to v4.37. Stack alphabets are `Bool` or `M.Γ`, all finite. -/
theorem oai_to_tm2 (M : FiniteMultiTapeMachine) :
    ∃ (tm : Turing.FinTM2) (_ : ∀ k, Finite (tm.Γ k)) (ein : Bool → tm.Γ tm.k₀)
      (eout : Bool → tm.Γ tm.k₁) (c : ℕ), Function.Injective eout ∧
      ∀ input b t, MultiTapeHaltsIn M input b t →
        Nonempty (Turing.TM2OutputsInTime tm (input.map ein) (some [eout b])
          (c * (t + input.length + 1))) := by
  refine ⟨WeakETHBridge.Sim.tm M, fun k => ?_, id, id, 2 * Fintype.card M.K + 4,
    Function.injective_id, fun input b t h => ?_⟩
  · change Finite (WeakETHBridge.Sim.SΓ M (k : WeakETHBridge.Sim.Stk M))
    cases k <;> exact Finite.of_fintype _
  · obtain ⟨e⟩ := WeakETHBridge.Sim.simulate M input b t h
    have hid : ∀ l : List Bool, List.map (fun x => x) l = l := fun l => List.map_id' l
    exact ⟨by
      unfold Turing.TM2OutputsInTime at e ⊢
      exact (hid input).symm ▸ e⟩

/-- **Step (b): Mathlib `FinTM2` → cslib, polynomial overhead in a general clock (new
infrastructure).** cslib-frontier's bridge `TM2ComputableInPolyTime.computableInPolyTime` only
allows polynomial clocks, because it counts steps with `unary_eval p`. For an exponential clock,
iterate cslib's per-step simulation `Turing.TM2.stepTotal_polyTime` with
`ComputableTidilyInTimeAndSpace.iterateWhile` until the label is `none`; configurations stay of
size `O(n + T)` by `Turing.TM2.iterate_stepTotal_stack_le` and `Turing.TM2.length_encCfg_le`. -/
theorem tm2_timeO {α : Type} (enc : α ↪ List Bool) (tm : Turing.FinTM2) [∀ k, Finite (tm.Γ k)]
    (ein : Bool → tm.Γ tm.k₀) (eout : Bool → tm.Γ tm.k₁) (heout : Function.Injective eout)
    (g : α → Bool) (T : α → ℕ)
    (h : ∀ a, Nonempty (Turing.TM2OutputsInTime tm ((enc a).map ein) (some [eout (g a)]) (T a))) :
    ∃ k : ℕ, ComputableInTimeO g enc encBool
      fun a => ((T a + (enc a).length + 1 : ℕ) : ℝ) ^ k :=
  Turing.TM2.computableInTimeO_bool_of_outputsInTime enc tm ein eout heout g T h

/-- **Simulation.** An OpenAI finite multitape machine halting with answer `g a` within `T a`
steps on `enc a` is simulated by a cslib binary multitape machine within a polynomial of
`T a + |enc a|`. Composition of steps (a) and (b). -/
theorem oai_sim {α : Type} (enc : α ↪ List Bool) (M : FiniteMultiTapeMachine) (g : α → Bool)
    (T : α → ℕ) (h : ∀ a, MultiTapeHaltsIn M (enc a) (g a) (T a)) :
    ∃ k : ℕ, ComputableInTimeO g enc encBool
      fun a => ((T a + (enc a).length + 1 : ℕ) : ℝ) ^ k := by
  obtain ⟨tm, hfin, ein, eout, c, heout, hsim⟩ := oai_to_tm2 M
  obtain ⟨k, hk⟩ := tm2_timeO enc tm ein eout heout g
    (fun a => c * (T a + (enc a).length + 1)) (fun a => hsim _ _ _ (h a))
  refine ⟨k, hk.mono ((c + 1) ^ k) (fun a => ?_) (fun _ => by positivity)⟩
  have hle : (c * (T a + (enc a).length + 1) + (enc a).length + 1 : ℕ) ≤
      (c + 1) * (T a + (enc a).length + 1) := by nlinarith
  have hle' : ((c * (T a + (enc a).length + 1) + (enc a).length + 1 : ℕ) : ℝ) ^ k ≤
      ((c + 1 : ℕ) : ℝ) ^ k * ((T a + (enc a).length + 1 : ℕ) : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle) k
  have h0 : (0 : ℝ) ≤ ((c : ℝ) + 1) ^ k := by positivity
  push_cast at hle' ⊢
  linarith

/-- Exponential arithmetic: a polynomial of `2 ^ (C v^p) * (1 + v + n)^d + n + 1`, with `v ≤ n`,
is within `2 ^ (C' (v+1)^p) * (n+1)^e`. -/
theorem powerExp_of_poly_bound {α : Type} (len μ T : α → ℕ) {C d k : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hμ : ∀ a, μ a ≤ len a)
    (hT : ∀ a, (T a : ℝ) ≤ (2 : ℝ) ^ (C * (μ a : ℝ) ^ p) * ((1 + μ a + len a : ℕ) : ℝ) ^ d) :
    ∃ C' e : ℕ, ∀ a, ((T a + len a + 1 : ℕ) : ℝ) ^ k ≤
      (2 : ℝ) ^ (C' * (μ a + 1 : ℝ) ^ p) * ((len a : ℝ) + 1) ^ e := by
  refine ⟨k * C + k * (d + 1), (d + 1) * k, fun a => ?_⟩
  have hn : (0 : ℝ) ≤ len a := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ μ a := Nat.cast_nonneg _
  have hmn : (μ a : ℝ) ≤ len a := by exact_mod_cast hμ a
  have hq : 1 ≤ ((μ a : ℝ) + 1) ^ p := Real.one_le_rpow (by linarith) hp
  have hmp : (μ a : ℝ) ^ p ≤ ((μ a : ℝ) + 1) ^ p := Real.rpow_le_rpow hm0 (by linarith) hp
  set X : ℝ := (2 : ℝ) ^ ((C : ℝ) * (μ a : ℝ) ^ p) with hXdef
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hB1 : (1 : ℝ) ≤ len a + 1 := by linarith
  have hY : ((1 + μ a + len a : ℕ) : ℝ) ≤ 2 * ((len a : ℝ) + 1) := by push_cast; linarith
  have hT' : (T a : ℝ) ≤ X * (2 ^ d * ((len a : ℝ) + 1) ^ d) := by
    rw [← mul_pow]
    exact (hT a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hY d)
      (by positivity))
  set A : ℝ := 2 ^ d * ((len a : ℝ) + 1) ^ d
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hB1)
  have hXA : 1 ≤ X * A := one_le_mul_of_one_le_of_one_le hX1 hA1
  have hbase : ((T a + len a + 1 : ℕ) : ℝ) ≤ 2 * (X * A) * ((len a : ℝ) + 1) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hB1 (by linarith : (0 : ℝ) ≤ X * A),
      mul_le_mul_of_nonneg_right hXA (by linarith : (0 : ℝ) ≤ (len a : ℝ) + 1)]
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  have hXk : X ^ k = (2 : ℝ) ^ ((k * C : ℕ) * (μ a : ℝ) ^ p) := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have heq : (2 * (X * A) * ((len a : ℝ) + 1)) ^ k =
      (2 : ℝ) ^ ((((d + 1) * k : ℕ) : ℝ) + (k * C : ℕ) * (μ a : ℝ) ^ p) *
        ((len a : ℝ) + 1) ^ ((d + 1) * k) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← hXk]
    simp only [A, mul_pow, ← pow_mul]
    ring
  have hexp : (((d + 1) * k : ℕ) : ℝ) + (k * C : ℕ) * (μ a : ℝ) ^ p ≤
      ((k * C + k * (d + 1) : ℕ) : ℝ) * ((μ a : ℝ) + 1) ^ p := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hmp (by positivity : (0 : ℝ) ≤ k * C),
      mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) * k)]
  refine hpow.trans (heq.trans_le ?_)
  gcongr
  norm_num

/-- The number of variables is at most the length of the encoding (unary header). -/
theorem v_le_length (x : Inst) : x.1 ≤ (Inst.enc x).length := by
  change x.1 ≤ (Encoding.encodeCNF x.2.1).length
  simp [Encoding.encodeCNF, Encoding.encodeNat]

/-- An OpenAI power-saving decider gives a cslib power-saving decider on OpenAI instances. -/
theorem oai_powerExp {η : ℝ} {C d : ℕ} {M : FiniteMultiTapeMachine} (hη : η < 1)
    (hM : ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (satAnswer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d) :
    DecidableInPowerExpTime InstSAT Inst.enc (fun x => x.1) (1 - η) := by
  choose T hT hTle using fun x : Inst => hM x.1 x.2.1 x.2.2
  obtain ⟨k, hk⟩ := oai_sim Inst.enc M (fun x => satAnswer x.1 x.2.1) T hT
  obtain ⟨C', e, hb⟩ := powerExp_of_poly_bound (fun x => (Inst.enc x).length) (fun x : Inst => x.1)
    T (k := k) (p := 1 - η) (by linarith) v_le_length (fun x => hTle x)
  refine ⟨C', e, decidableInTimeO_iff_exists_computableInTimeO.mpr
    ⟨fun x => satAnswer x.1 x.2.1, fun x => ?_, hk.mono 1 (fun x => by have := hb x; push_cast at this ⊢; linarith)
      (fun _ => by positivity)⟩⟩
  simp [InstSAT, satAnswer]

/-! ### The reduction from cslib formulas -/

/-- The fixed unsatisfiable instance: the empty clause over no variables. -/
def unsatInst : Inst := ⟨0, {∅}, by intro C hC; simp at hC; simp [hC]⟩

theorem unsatInst_not_sat : unsatInst ∉ InstSAT := by
  rintro ⟨a, ha⟩
  have h := of_decide_eq_true ha ∅ (Finset.mem_singleton_self _)
  simp [SAT.Clause.eval] at h

/-- The distinct variables are listed once each, so there are `numVars` of them. -/
theorem length_distinctVars (φ : CNF ℕ) : φ.distinctVars.length = φ.numVars := by
  rw [CNF.numVars, ← CNF.distinctVars_toFinset, List.toFinset_card_of_nodup φ.nodup_distinctVars]

/-- Index of a variable among the distinct variables of `φ`, clamped into `Fin (numVars + 1)`
(one spare variable avoids the empty type `Fin 0`). -/
def varIdx (φ : CNF ℕ) (x : ℕ) : Fin (φ.numVars + 1) :=
  ⟨min (φ.distinctVars.idxOf x) φ.numVars, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem varIdx_val {φ : CNF ℕ} {x : ℕ} (hx : x ∈ φ.vars) :
    (varIdx φ x).val = φ.distinctVars.idxOf x := by
  have h := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hx)
  rw [length_distinctVars] at h
  simp [varIdx, min_eq_left h.le]

/-- Rename a cslib literal into OpenAI's literal over `Fin (numVars + 1)`. -/
def renLit (φ : CNF ℕ) (l : Literal ℕ) : SAT.Literal (Fin (φ.numVars + 1)) := ⟨varIdx φ l.1, l.2⟩

/-- Rename every clause; duplicates collapse in `Finset`. -/
def renCNF (φ : CNF ℕ) : SAT.CNF (Fin (φ.numVars + 1)) :=
  (φ.map fun c => (c.map (renLit φ)).toFinset).toFinset

theorem renCNF_width {φ : CNF ℕ} (h : ∀ c ∈ φ, c.length ≤ 3) : SAT.WidthAtMost 3 (renCNF φ) := by
  intro C hC
  simp only [renCNF, List.mem_toFinset, List.mem_map] at hC
  obtain ⟨c, hc, rfl⟩ := hC
  exact (List.toFinset_card_le _).trans ((List.length_map _).trans_le (h c hc))

open Classical in
/-- The reduction. -/
noncomputable def reduce (φ : CNF ℕ) : Inst :=
  if h : ∀ c ∈ φ, c.length ≤ 3 then ⟨φ.numVars + 1, renCNF φ, renCNF_width h⟩ else unsatInst

/-- Renaming preserves satisfiability. -/
theorem renCNF_sat_iff (φ : CNF ℕ) : SAT.Satisfiable (renCNF φ) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun x => a (varIdx φ x), ?_⟩
    simp only [SAT.CNF.eval, decide_eq_true_eq, renCNF, List.mem_toFinset, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at ha
    simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true]
    intro c hc
    have := ha c hc
    simp only [SAT.Clause.eval, decide_eq_true_eq, List.mem_toFinset, List.mem_map] at this
    obtain ⟨_, ⟨l, hl, rfl⟩, hev⟩ := this
    exact ⟨l, hl, by simpa [renLit, SAT.Literal.eval, Literal.eval] using hev⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ (φ.distinctVars.getD i 0), ?_⟩
    simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true] at hσ
    simp only [SAT.CNF.eval, decide_eq_true_eq, renCNF, List.mem_toFinset, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro c hc
    obtain ⟨l, hl, hev⟩ := hσ c hc
    simp only [SAT.Clause.eval, decide_eq_true_eq, List.mem_toFinset, List.mem_map]
    refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
    have hx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
    have hlt := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hx)
    have hget : (φ.distinctVars[φ.distinctVars.idxOf l.1]?).getD 0 = l.1 := by
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]
    simpa [renLit, SAT.Literal.eval, Literal.eval, varIdx_val hx, hget] using hev

theorem reduce_mem (φ : CNF ℕ) : φ ∈ KSAT 3 ↔ reduce φ ∈ InstSAT := by
  by_cases h : ∀ c ∈ φ, c.length ≤ 3
  · rw [reduce, dite_eq_left_of_eq_true (eq_true h)]
    change (_ ∧ _) ↔ SAT.Satisfiable (renCNF φ)
    rw [renCNF_sat_iff]
    exact and_iff_right h
  · rw [reduce, dite_eq_right_of_eq_false (eq_false h)]
    exact iff_of_false (fun hk => h hk.1) unsatInst_not_sat

theorem reduce_size (φ : CNF ℕ) :
    ((reduce φ).1 + 1 : ℝ) ≤ ((1 : ℕ) + 1 : ℝ) * (φ.numVars + 1 : ℝ) ^ (1 : ℝ) := by
  have h0 : (0 : ℝ) ≤ φ.numVars := Nat.cast_nonneg _
  by_cases h : ∀ c ∈ φ, c.length ≤ 3
  · rw [reduce, dite_eq_left_of_eq_true (eq_true h), Real.rpow_one]; push_cast; linarith
  · rw [reduce, dite_eq_right_of_eq_false (eq_false h), Real.rpow_one]; simp only [unsatInst]; push_cast; linarith

/-! ### The re-encoding as list computations

`reencBits φ` computes `Inst.enc (reduce φ)` with plain list operations: literal codes from
first-occurrence indices, duplicates erased by equality, `mergeSort`, and OpenAI's framing. -/

/-- A literal's code: twice the index of its variable among `L`, plus its polarity. -/
def litCode (L : List ℕ) (l : Literal ℕ) : ℕ := 2 * L.idxOf l.1 + (if l.2 then 1 else 0)

/-- Erase duplicates, then sort. -/
def sortDedup {β : Type} [LinearOrder β] (l : List β) : List β :=
  (l.eraseDupsBy fun a b => decide (a = b)).mergeSort fun a b => decide (a ≤ b)

/-- OpenAI's code list of one clause. -/
def clauseCodes (L : List ℕ) (c : Clause ℕ) : List ℕ := sortDedup (c.map (litCode L))

/-- OpenAI's sorted list of clause code lists. -/
def body (φ : CNF ℕ) : List (List ℕ) := sortDedup (φ.map (clauseCodes φ.distinctVars))

/-- The width test. -/
def width3 (φ : CNF ℕ) : Bool := φ.all fun c => decide (c.length ≤ 3)

/-- The re-encoding as a word. -/
def reencBits (φ : CNF ℕ) : List Bool :=
  if width3 φ then
    Encoding.encodeNat (φ.distinctVars.length + 1) ++
      Encoding.encodeList (Encoding.encodeList Encoding.encodeNat) (body φ)
  else Inst.enc unsatInst

theorem sortDedup_nodup {β : Type} [LinearOrder β] (l : List β) : (sortDedup l).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_eraseDupsBy_eq l)

theorem mem_sortDedup {β : Type} [LinearOrder β] {l : List β} {x : β} :
    x ∈ sortDedup l ↔ x ∈ l := by
  rw [sortDedup, List.mem_mergeSort, List.mem_eraseDupsBy_eq]

theorem sortDedup_pairwise {β : Type} [LinearOrder β] (l : List β) :
    (sortDedup l).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : β => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (fun a b => by simpa using le_total a b) (l.eraseDupsBy fun a b => decide (a = b))
  exact h.imp (fun h => of_decide_eq_true h)

/-- `Finset.sort` is the sorted, duplicate-free list with the same elements. -/
theorem sort_eq_sortDedup {β : Type} [LinearOrder β] (s : Finset β) (l : List β)
    (hm : ∀ x, x ∈ l ↔ x ∈ s) : s.sort (· ≤ ·) = sortDedup l := by
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ hab hba => le_antisymm hab hba)
    (Finset.pairwise_sort _ _) (sortDedup_pairwise l) ?_
  refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _) (sortDedup_nodup l) ?_
  ext x
  simp [mem_sortDedup, hm]

theorem literalCode_renLit {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) {l : Literal ℕ} (hl : l ∈ c) :
    Encoding.literalCode (renLit φ l) = litCode φ.distinctVars l := by
  have hx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
  simp only [Encoding.literalCode, renLit, litCode, varIdx_val hx]
  congr 1

theorem clauseNumbers_ren {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ) :
    Encoding.clauseNumbers (c.map (renLit φ)).toFinset = clauseCodes φ.distinctVars c := by
  refine sort_eq_sortDedup _ _ fun x => ?_
  simp only [List.mem_map, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨_, ⟨l, hl, rfl⟩, literalCode_renLit hc hl⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, (literalCode_renLit hc hl).symm⟩

theorem cnfNumbers_ren (φ : CNF ℕ) : Encoding.cnfNumbers (renCNF φ) = body φ := by
  refine sort_eq_sortDedup _ _ fun x => ?_
  simp only [renCNF, List.mem_map, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨_, ⟨c, hc, rfl⟩, clauseNumbers_ren hc⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, (clauseNumbers_ren hc).symm⟩

theorem width3_iff (φ : CNF ℕ) : width3 φ = true ↔ ∀ c ∈ φ, c.length ≤ 3 := by
  simp [width3]

theorem enc_reduce (φ : CNF ℕ) : Inst.enc (reduce φ) = reencBits φ := by
  by_cases h : ∀ c ∈ φ, c.length ≤ 3
  · rw [reduce, dite_eq_left_of_eq_true (eq_true h), reencBits, if_pos ((width3_iff φ).mpr h)]
    change Encoding.encodeCNF (renCNF φ) = _
    rw [Encoding.encodeCNF, Encoding.encodeCNFBody, cnfNumbers_ren, length_distinctVars]
  · rw [reduce, dite_eq_right_of_eq_false (eq_false h), reencBits,
      if_neg (fun hw => h ((width3_iff φ).mp hw))]

/-! ### Polynomial time of the re-encoding -/

section PolyTime

open Turing.MultiTapeTM.ComputableInPolyTime

/-- OpenAI's `frame` is cslib's `delimit`. -/
theorem frame_eq_delimit (w : List Bool) : Encoding.frame w = Cslib.Encoding.delimit w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Encoding.frame, List.foldr_cons] at ih ⊢
    rw [ih]; simp [Cslib.Encoding.delimit]

theorem encodeList_eq {α : Type} (f : α → List Bool) (l : List α) :
    Encoding.encodeList f l =
      l.flatMap (fun a => true :: Cslib.Encoding.delimit (f a)) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Encoding.encodeList, ih, frame_eq_delimit]

theorem poly_encodeNat : ComputableInPolyTime Encoding.encodeNat encUnary encBits :=
  (bitsAppend (bitsReplicate true) (const [false])).of_enc_eq fun _ => rfl

theorem poly_encodeList {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f : α → List Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f encA encBits) :
    ComputableInPolyTime (fun x => Encoding.encodeList f (list x)) encIn encBits := by
  have hitem : ComputableInPolyTime (fun p : γ × α => true :: Cslib.Encoding.delimit (f p.2))
      (encPair encIn encA) encBits :=
    bitsCons (const true) (delimit.comp (hf.comp (snd encIn encA)))
  exact (bitsAppend (flatMapToBitsWithInput
    (f := fun _ a => true :: Cslib.Encoding.delimit (f a)) hlist hitem) (const [false])).of_enc_eq
    fun x => by simp [encodeList_eq]

/-- Erasing duplicates and sorting is polynomial time, given a polynomial-time comparison. -/
theorem poly_sortDedup {γ β : Type} [LinearOrder β] {encIn : γ ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List β}
    (hlist : ComputableInPolyTime list encIn (encList encB))
    (hle : ComputableInPolyTime (fun p : β × β => decide (p.1 ≤ p.2)) (encPair encB encB)
      encBool) :
    ComputableInPolyTime (fun x => sortDedup (list x)) encIn (encList encB) := by
  have hdup := eraseDupsByWithInput (r := fun _ a b => decide (a = b)) hlist
    (decide_eq' ((snd encIn encB).comp (fst (encPair encIn encB) encB)) (snd _ encB))
  exact mergeSortWithInput (r := fun _ a b => a ≤ b) hdup
    (hle.comp (((snd encIn encB).comp (fst (encPair encIn encB) encB)).prod (snd _ encB)))
    (fun _ _ _ _ hab hbc => hab.trans hbc) (fun _ a b => le_total a b)

/-- The width test is polynomial time. -/
theorem poly_width3 : ComputableInPolyTime width3 encCNF encBool :=
  allWith (par := id) (list := id)
    (test := fun p : CNF ℕ × Clause ℕ => decide (p.2.length ≤ 3))
    (unary_le' ((length_list _).comp (snd encCNF _)) (const 3)) (id') (id')

/-- Literal codes are polynomial time. -/
theorem poly_litCode : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => litCode p.1 p.2)
    (encPair (encList encNat) (encProd encNat encBool)) encUnary := by
  have hidx := idxOfWithInput (fst (encList encNat) (encProd encNat encBool))
    ((fst encNat encBool).comp (snd (encList encNat) (encProd encNat encBool)))
  have hbit : ComputableInPolyTime (fun p : List ℕ × Literal ℕ => if p.2.2 then 1 else 0)
      (encPair (encList encNat) (encProd encNat encBool)) encUnary :=
    ite' ((snd encNat encBool).comp (snd (encList encNat) (encProd encNat encBool)))
      (const 1) (const 0)
  exact (unary_add.comp ((unary_add.comp (hidx.prod hidx)).prod hbit)).of_enc_eq
    fun p => by simp [litCode, two_mul]

/-- Clause code lists are polynomial time. -/
theorem poly_clauseCodes : ComputableInPolyTime
    (fun p : List ℕ × Clause ℕ => clauseCodes p.1 p.2)
    (encPair (encList encNat) (encList (encProd encNat encBool))) (encList encUnary) := by
  have hmap := mapWithInput (f := fun (p : List ℕ × Clause ℕ) (l : Literal ℕ) => litCode p.1 l)
    (snd (encList encNat) (encList (encProd encNat encBool)))
    (poly_litCode.comp (((fst (encList encNat) (encList (encProd encNat encBool))).comp
      (fst _ (encProd encNat encBool))).prod (snd _ (encProd encNat encBool))))
  exact poly_sortDedup hmap unary_le

theorem encodeNat_append_lt (m n : ℕ) (X Y : List Bool) :
    Encoding.encodeNat m ++ X < Encoding.encodeNat n ++ Y ↔ m < n ∨ m = n ∧ X < Y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [Encoding.encodeNat, List.cons_lt_cons_iff]
    | succ n => simp [Encoding.encodeNat, List.replicate_succ, List.cons_lt_cons_iff]
  | succ m ih =>
    cases n with
    | zero => simp [Encoding.encodeNat, List.replicate_succ, List.cons_lt_cons_iff]
    | succ n =>
      have := ih n
      simp only [Encoding.encodeNat, List.replicate_succ, List.cons_append] at this ⊢
      rw [List.cons_lt_cons_iff, this]
      simp only [lt_self_iff_false, not_false_eq_true, true_and, false_or]
      constructor
      · rintro (h | ⟨rfl, h⟩) <;> first | (left; omega) | (right; exact ⟨by omega, h⟩)
      · rintro (h | ⟨h, h'⟩)
        · left; omega
        · right; exact ⟨by omega, h'⟩

/-- The key of a list of numbers: their unary codes, concatenated. -/
def numsKey (l : List ℕ) : List Bool := l.flatMap Encoding.encodeNat

theorem numsKey_lt_iff (a b : List ℕ) : a < b ↔ numsKey a < numsKey b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [numsKey]
    | cons y b => cases y <;> simp [numsKey, Encoding.encodeNat, List.replicate_succ]
  | cons x a ih =>
    cases b with
    | nil => simp [numsKey, Encoding.encodeNat]
    | cons y b =>
      simp only [numsKey, List.flatMap_cons] at ih ⊢
      rw [encodeNat_append_lt, List.cons_lt_cons_iff, ← ih]

theorem numsKey_le_iff (a b : List ℕ) : a ≤ b ↔ numsKey a ≤ numsKey b := by
  rw [← not_lt, ← not_lt, numsKey_lt_iff]

/-- Lexicographic order on lists of numbers, through the injective key `flatMap encodeNat`. -/
theorem poly_listLe : ComputableInPolyTime (fun p : List ℕ × List ℕ => decide (p.1 ≤ p.2))
    (encPair (encList encUnary) (encList encUnary)) encBool := by
  have hk1 : ComputableInPolyTime (fun p : List ℕ × List ℕ => numsKey p.1)
      (encPair (encList encUnary) (encList encUnary)) encBits :=
    flatMapToBitsWithInput (f := fun _ n => Encoding.encodeNat n) (fst _ _)
      (poly_encodeNat.comp (snd _ encUnary))
  have hk2 : ComputableInPolyTime (fun p : List ℕ × List ℕ => numsKey p.2)
      (encPair (encList encUnary) (encList encUnary)) encBits :=
    flatMapToBitsWithInput (f := fun _ n => Encoding.encodeNat n) (snd _ _)
      (poly_encodeNat.comp (snd _ encUnary))
  exact (ComputableInPolyTime.bits_lex_le.comp (hk1.prod hk2)).of_enc_eq
    fun p => by simp [numsKey_le_iff]

theorem poly_body : ComputableInPolyTime body encCNF (encList (encList encUnary)) := by
  have hmap := mapWithInput (f := fun (φ : CNF ℕ) (c : Clause ℕ) => clauseCodes φ.distinctVars c)
    (id' (encIn := encCNF))
    (poly_clauseCodes.comp ((Cslib.Complexity.SAT.computableInPolyTime_distinctVars.comp
      (fst encCNF (encList (encProd encNat encBool)))).prod
      (snd encCNF (encList (encProd encNat encBool)))))
  exact poly_sortDedup hmap poly_listLe

theorem reencBits_polyTime : ComputableInPolyTime reencBits encCNF encBits :=
  ite' poly_width3
    (bitsAppend (poly_encodeNat.comp (unary_succ.comp ((length_list encNat).comp
      Cslib.Complexity.SAT.computableInPolyTime_distinctVars)))
      (poly_encodeList poly_body (poly_encodeList (id') poly_encodeNat)))
    (const _)

end PolyTime

/-- **Re-encoding.** The reduction is polynomial-time from `encCNF` to `encodeCNF`. -/
theorem reduce_polyTime : ComputableInPolyTime reduce encCNF Inst.enc :=
  reencBits_polyTime.of_enc_eq fun φ => enc_reduce φ

/-! ### The edge -/

theorem cslib_imp_oai :
    Cslib.Complexity.WeakETH → OAI.Computability.MultitapeWeakETH.WeakETH := by
  rintro hweak ⟨η, C, d, M, hη0, hη1, hM⟩
  have hB := oai_powerExp hη1 hM
  have hA := DecidableInPowerExpTime.of_polyTime_reduction (b := 1) reduce_polyTime reduce_mem
    (K := 1) reduce_size zero_le_one (by linarith) hB
  rw [one_mul] at hA
  exact hweak (1 - η) (by linarith) (by linarith) hA

end WeakETHSquare.CslibImpOAI

/-! ## Edge 2: `oai_imp_cslib`, by contrapositive

A cslib power-saving decider for `KSAT 3` gives an OpenAI one:
* `instToCNF` decodes OpenAI instances, renaming variable `i` to `wv i = 2^(i+1) - 1`.
* `parse` is a finite-state transducer from OpenAI's `encodeCNF` word to cslib's `encCNF` word, so
  `instToCNF_polyTime` follows from `foldl_of_bounded_growth` with constant growth.
* `cslib_to_oai_sim` runs a cslib binary multitape decider step for step on an OpenAI
  `FiniteMultiTapeMachine` (`simM`), tracking input-head clamping in the state.
* `oai_imp_cslib` assembles these through `DecidableInPowerExpTime.of_polyTime_reduction`
  (`b = 1`) and the bound conversion `(v+1)^p ≤ v^p + 1`. -/

namespace WeakETHSquare.OAIImpCslib

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT
open OAI.Computability.MultitapeWeakETH WeakETHSquare.CslibImpOAI

/-! ### Simulating cslib machines on OpenAI machines -/

section Sim

variable {k : ℕ} {State : Type} [Finite State] (tm : Turing.MultiTapeTM k Bool State)

/-- Head moves of signs. -/
def toMove : SignType → HeadMove
  | .neg => .left
  | .zero => .stay
  | .pos => .right

theorem toMove_nth {Γ : Type} [Inhabited Γ] (m : SignType) (T : Turing.Tape Γ) (j : ℤ) :
    ((toMove m).apply T).nth j = T.nth (j + (m : ℤ)) := by
  cases m
  · simp [toMove, HeadMove.apply]
  · simp [toMove, HeadMove.apply, Turing.Tape.move_left_nth, sub_eq_add_neg]
  · simp [toMove, HeadMove.apply, Turing.Tape.move_right_nth]

theorem mk₁_nth {Γ : Type} [Inhabited Γ] (l : List Γ) (j : ℤ) :
    (Turing.Tape.mk₁ l).nth j = if 0 ≤ j then l.getI j.toNat else default := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk'_nth_nat, Turing.ListBlank.nth_mk]
  · simp only [Int.negSucc_lt_zero, if_neg (not_le.mpr (Int.negSucc_lt_zero n))]
    change (Turing.ListBlank.mk ([] : List Γ)).nth n = default
    rw [Turing.ListBlank.nth_mk]; simp

/-- The input symbol at native position `q` (`0` and `|w|+1` are the blank boundaries). -/
def inputSym (input : List Bool) (q : ℤ) : Option Bool :=
  if 1 ≤ q then input[(q - 1).toNat]? else none

/-- One step of the simulator. The state is the cslib state, the direction of the last actual
input-head move (`true` = right), and the last output symbol. -/
noncomputable def simCode :
    MultiTapeCode (Option (Fin k)) (Option Bool) (Option State × Bool × Option Bool) :=
  fun q heads =>
    match q.1 with
    | none => none
    | some st =>
      let act := tm.tr st (heads none) (fun i => heads (some i))
      let clamp : Bool := (heads none).isNone &&
        (if q.2.1 then decide (act.inputTape = 1) else decide (act.inputTape = -1))
      let mvIn : SignType := if clamp then 0 else act.inputTape
      let side' : Bool := if mvIn = 1 then true else if mvIn = -1 then false else q.2.1
      some ((act.state, side', act.output.or q.2.2),
        fun j => match j with
          | none => heads none
          | some i => ((act.workTapes i).1).getD (heads (some i)),
        fun j => match j with
          | none => toMove mvIn
          | some i => toMove (act.workTapes i).2)

/-- The simulating OpenAI machine. -/
noncomputable def simM : FiniteMultiTapeMachine where
  K := Option (Fin k)
  inputTape := none
  Γ := Option Bool
  Q := Option State × Bool × Option Bool
  stateFinite := Fintype.ofFinite _
  initialState := (some tm.q₀, true, none)
  inputSymbol := some
  input_injective := Option.some_injective _
  input_ne_blank := fun _ => Option.some_ne_none _
  code := simCode tm
  accept := fun q => q.2.2 == some true

/-- The simulation relation. -/
structure SimRel {input : List Bool} (cfg : Turing.Cfg k Bool State input)
    (c : MultiTapeCfg (Option (Fin k)) (Option Bool) (Option State × Bool × Option Bool)) :
    Prop where
  state : c.q.1 = cfg.state
  out : c.q.2.2 = cfg.output.getLast?
  side : cfg.inputSymbol = none → (c.q.2.1 = false ↔ cfg.inputPos.val = 0)
  inp : ∀ j : ℤ, (c.tapes none).nth j = inputSym input (cfg.inputPos.val + j)
  work : ∀ i j, (c.tapes (some i)).nth j = cfg.workTapes i (cfg.workTapePos i + j)

theorem inputSymbol_eq {input : List Bool} (cfg : Turing.Cfg k Bool State input) :
    cfg.inputSymbol = inputSym input cfg.inputPos.val := by
  have hp := cfg.inputPos.isLt
  by_cases hb : cfg.inputPos.val = 0 ∨ cfg.inputPos.val = input.length + 1
  · rw [Turing.inputSymbol_eq_none_of_boundary hb]
    unfold inputSym
    split_ifs with h1
    · rw [List.getElem?_eq_none]; omega
    · rfl
  · rw [Turing.inputSymbolInner (cfg.inputPos.val - 1) (by omega) (by omega)]
    unfold inputSym
    rw [if_pos (by omega), List.getElem?_eq_getElem (by omega)]
    congr 2
    omega

theorem inputSym_none {input : List Bool} {q : ℤ} (h0 : 0 ≤ q) (h1 : q ≤ input.length + 1)
    (h : inputSym input q = none) : q = 0 ∨ q = input.length + 1 := by
  unfold inputSym at h
  split_ifs at h with hq
  · rw [List.getElem?_eq_none_iff] at h; omega
  · omega

theorem getLast?_append_toList (l : List Bool) (o : Option Bool) :
    (l ++ o.toList).getLast? = o.or l.getLast? := by
  cases o <;> simp

theorem simRel_init (input : List Bool) :
    SimRel (Turing.MultiTapeNTM.initCfg tm.toMultiTapeNTM input) ((simM tm).init input) where
  state := rfl
  out := rfl
  side := fun _ => ⟨fun h => Bool.noConfusion h,
    fun h => by simp [Turing.MultiTapeNTM.initCfg, Turing.Cfg.init] at h⟩
  inp := fun j => by
    change (Turing.Tape.mk₁ (input.map some) : Turing.Tape (Option Bool)).nth j =
      inputSym input ((1 : Fin (input.length + 2)).val + j)
    rw [mk₁_nth, Fin.val_one]
    unfold inputSym
    by_cases hj : 0 ≤ j
    · rw [if_pos hj, if_pos (by omega), List.getI_eq_getElem?_getD, List.getElem?_map]
      simp only [Nat.cast_one, add_sub_cancel_left]
      cases input[j.toNat]? <;> rfl
    · rw [if_neg hj, if_neg (by omega)]; rfl
  work := fun i j => by
    change (Turing.Tape.mk₁ ([] : List (Option Bool))).nth j = (none : Option Bool)
    rw [mk₁_nth]
    split_ifs <;> rfl

theorem simRel_halt {input : List Bool} {cfg : Turing.Cfg k Bool State input} {c}
    (h : SimRel cfg c) (hs : cfg.state = none) : multiTapeStep (simCode tm) c = none := by
  simp only [multiTapeStep, simCode, h.state, hs, Option.map_none]

theorem inputSym_some {input : List Bool} {q : ℤ} (h : inputSym input q ≠ none) :
    1 ≤ q ∧ q ≤ input.length := by
  unfold inputSym at h
  split_ifs at h with hq
  · refine ⟨hq, ?_⟩
    by_contra hc
    exact h (List.getElem?_eq_none (by omega))
  · exact absurd rfl h

/-- The clamped input move is the simulator's move. -/
theorem clamp_spec {input : List Bool} (cfg : Turing.Cfg k Bool State input) (side : Bool)
    (m : SignType) (hside : cfg.inputSymbol = none → (side = false ↔ cfg.inputPos.val = 0)) :
    ((Turing.moveInputPos cfg.inputPos m).val : ℤ) = cfg.inputPos.val +
      (((if (cfg.inputSymbol.isNone && (if side then decide (m = 1) else decide (m = -1)))
        then 0 else m : SignType)) : ℤ) := by
  rw [Turing.val_moveInputPos_eq]
  have hp := cfg.inputPos.isLt
  by_cases hn : cfg.inputSymbol = none
  · have hb := inputSym_none (input := input) (q := cfg.inputPos.val) (by positivity) (by omega)
      ((inputSymbol_eq cfg).symm.trans hn)
    have hs := hside hn
    cases side <;> cases m <;> simp_all <;> omega
  · have hb := inputSym_some (fun h => hn ((inputSymbol_eq cfg).trans h))
    have hnn : cfg.inputSymbol.isNone = false := by
      cases h' : cfg.inputSymbol <;> simp_all
    rw [hnn, Bool.false_and, if_neg Bool.false_ne_true]
    cases m <;> simp <;> omega

theorem simRel_step {input : List Bool} {cfg : Turing.Cfg k Bool State input} {c} {st : State}
    (h : SimRel cfg c) (hs : cfg.state = some st) :
    ∃ c', multiTapeStep (simCode tm) c = some c' ∧ SimRel (tm.step cfg) c' := by
  have hin : (c.tapes none).head = cfg.inputSymbol := by
    rw [← Turing.Tape.nth_zero, h.inp 0, add_zero, inputSymbol_eq]
  have hw : ∀ i, (c.tapes (some i)).head = cfg.workTapeSymbols i := fun i => by
    rw [← Turing.Tape.nth_zero, h.work i 0, add_zero]; rfl
  have hstep := Turing.MultiTapeTM.step_of_state (tm := tm) hs
  simp only [multiTapeStep, simCode, h.state, hs, Option.map_some, Option.some.injEq,
    exists_eq_left']
  rw [hstep]
  set A := tm.tr st cfg.inputSymbol cfg.workTapeSymbols with hA
  have hA' : tm.tr st (c.tapes none).head (fun i => (c.tapes (some i)).head) = A := by
    rw [hin, funext hw]
  rw [hA']
  simp only [hin]
  have hmv := clamp_spec cfg c.q.2.1 A.inputTape h.side
  set mv : SignType := (if (cfg.inputSymbol.isNone &&
    (if c.q.2.1 then decide (A.inputTape = 1) else decide (A.inputTape = -1))) then 0
      else A.inputTape) with hmvdef
  have hp := cfg.inputPos.isLt
  have hp' := (Turing.moveInputPos cfg.inputPos A.inputTape).isLt
  constructor
  · rfl
  · show A.output.or c.q.2.2 = (cfg.output ++ A.output.toList).getLast?
    rw [getLast?_append_toList, h.out]
  · intro hn
    have hn' : inputSym input (Turing.moveInputPos cfg.inputPos A.inputTape).val = none :=
      (inputSymbol_eq (A.apply cfg)).symm.trans hn
    have hb := inputSym_none (by positivity) (by omega) hn'
    show (if mv = 1 then true else if mv = -1 then false else c.q.2.1) = false ↔
      (Turing.moveInputPos cfg.inputPos A.inputTape).val = 0
    revert hmv
    generalize mv = m
    intro hmv
    cases m
    · have hsame : cfg.inputSymbol = none := by
        rw [inputSymbol_eq]; convert hn' using 2; simp at hmv; omega
      have := h.side hsame
      simp only [SignType.zero_eq_zero, SignType.coe_zero, add_zero] at hmv ⊢
      simp only [show (0 : SignType) ≠ 1 by decide, show (0 : SignType) ≠ -1 by decide,
        if_false]
      rw [this]; omega
    · simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one] at hmv ⊢
      simp only [show (-1 : SignType) ≠ 1 by decide, if_false, if_true]
      simp only [true_iff]; omega
    · simp only [SignType.pos_eq_one, SignType.coe_one] at hmv ⊢
      simp only [if_true]
      simp only [Bool.true_eq_false, false_iff]; omega
  · intro j
    show ((toMove mv).apply ((c.tapes none).write cfg.inputSymbol)).nth j =
      inputSym input ((Turing.moveInputPos cfg.inputPos A.inputTape).val + j)
    rw [toMove_nth, ← hin, Turing.Tape.write_self, h.inp]
    congr 1
    rw [hmv]; ring
  · intro i j
    change ((toMove (A.workTapes i).2).apply ((c.tapes (some i)).write
        (((A.workTapes i).1).getD (c.tapes (some i)).head))).nth j = _
    rw [Turing.Action.apply_workTapes, Turing.Action.apply_workTapePos]
    rw [toMove_nth, Turing.Tape.write_nth, hw i]
    by_cases hj : j + ((A.workTapes i).2 : ℤ) = 0
    · rw [if_pos hj, show cfg.workTapePos i + ((A.workTapes i).2 : ℤ) + j = cfg.workTapePos i by
        omega]
      rcases hx : (A.workTapes i).1 with _ | s <;> simp [hx, Turing.Cfg.workTapeSymbols]
    · rw [if_neg hj, h.work i]
      have hne : cfg.workTapePos i + j + ((A.workTapes i).2 : ℤ) ≠ cfg.workTapePos i := by omega
      rw [show cfg.workTapePos i + ((A.workTapes i).2 : ℤ) + j =
        cfg.workTapePos i + (j + ((A.workTapes i).2 : ℤ)) by ring]
      rcases hx : (A.workTapes i).1 with _ | s
      · simp [hx]
      · simp only [hx]
        rw [Function.update_of_ne (by omega)]

end Sim

/-- **Simulation.** A cslib binary multitape computation of a Boolean function is run by
an OpenAI finite multitape machine. -/
theorem cslib_to_oai_sim {α : Type} (enc : α ↪ List Bool) (g : α → Bool) (t s : α → ℕ)
    (h : ComputableInTimeAndSpace g enc encBool t s) :
    ∃ M : FiniteMultiTapeMachine, ∀ a, MultiTapeHaltsIn M (enc a) (g a) (t a + 1) := by
  classical
  obtain ⟨kk, State, hfin, tm, htm⟩ := h
  refine ⟨simM tm, fun a => ?_⟩
  obtain ⟨rp, hhead, hhalt, hout, hlen, -⟩ :=
    Turing.MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp (htm a)
  have hlast : tm.runFrom (tm.initCfg (enc a)) rp.length = rp.last := by
    rw [← hhead, Turing.MultiTapeTM.runPath_last_eq_runFrom]
  have hex : ∃ j, (tm.runFrom (tm.initCfg (enc a)) j).state = none := ⟨rp.length, hlast ▸ hhalt⟩
  have hτ := Nat.find_spec hex
  have hτle : Nat.find hex ≤ rp.length := Nat.find_min' hex (hlast ▸ hhalt)
  have hrun : ∀ j ≤ Nat.find hex, ∃ c, runSteps (simM tm).step j (some ((simM tm).init (enc a))) =
      some c ∧ SimRel (tm.runFrom (tm.initCfg (enc a)) j) c := by
    intro j
    induction j with
    | zero => intro _; exact ⟨_, rfl, simRel_init tm (enc a)⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hr⟩ := ih (by omega)
      have hns : (tm.runFrom (tm.initCfg (enc a)) j).state ≠ none := Nat.find_min hex (by omega)
      obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hns
      obtain ⟨c', hc', hr'⟩ := simRel_step tm hr hst
      refine ⟨c', ?_, ?_⟩
      · change (fun oc : Option (simM tm).Cfg => oc.bind (simM tm).step)^[j + 1] _ = _
        rw [Function.iterate_succ_apply']
        change (runSteps (simM tm).step j (some ((simM tm).init (enc a)))).bind _ = _
        rw [hc]
        exact hc'
      · change SimRel (tm.step^[j + 1] _) c'
        rw [Function.iterate_succ_apply']
        exact hr'
  obtain ⟨c, hc, hr⟩ := hrun (Nat.find hex) le_rfl
  refine ⟨Nat.find hex, by omega, c, hc, simRel_halt tm hr hτ, ?_⟩
  have hfinal : (tm.runFrom (tm.initCfg (enc a)) (Nat.find hex)).output = [g a] := by
    rw [← Turing.MultiTapeTM.runFrom_eq_of_halt tm _ hτle hτ, hlast, hout]; rfl
  change (c.q.2.2 == some true) = g a
  rw [hr.out, hfinal]
  cases g a <;> rfl

/-! ### Decoding OpenAI instances

Variable `i` becomes `wv i = 2^(i+1) - 1`, whose binary digits are `i + 1` ones. This injective
renaming lets a finite-state transducer translate OpenAI's unary codes into cslib's encoding. -/

/-- The renamed variable. -/
def wv (i : ℕ) : ℕ := 2 ^ (i + 1) - 1

theorem wv_injective : Function.Injective wv := by
  intro i j h
  have hi := Nat.one_le_two_pow (n := i + 1)
  have hj := Nat.one_le_two_pow (n := j + 1)
  have : 2 ^ (i + 1) = 2 ^ (j + 1) := by unfold wv at h; omega
  have := Nat.pow_right_injective (le_refl 2) this
  omega

theorem bits_wv (i : ℕ) : (wv i).bits = List.replicate (i + 1) true := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : wv (i + 1) = 2 * wv i + 1 := by
      unfold wv; have := Nat.one_le_two_pow (n := i + 1); rw [pow_succ]; omega
    rw [h, Nat.bit1_bits, ih]; rfl

/-- Decode one literal code `2 i + b`. -/
def decCode (code : ℕ) : Literal ℕ := (wv (code / 2), code % 2 == 1)

/-- OpenAI instance to cslib formula. -/
def instToCNF (x : Inst) : CNF ℕ :=
  (Encoding.cnfNumbers x.2.1).map fun cl => cl.map decCode

theorem instToCNF_width (x : Inst) : ∀ c ∈ instToCNF x, c.length ≤ 3 := by
  intro c hc
  simp only [instToCNF, List.mem_map] at hc
  obtain ⟨cl, hcl, rfl⟩ := hc
  rw [List.length_map]
  simp only [Encoding.cnfNumbers, Finset.mem_sort, Finset.mem_image] at hcl
  obtain ⟨C, hC, rfl⟩ := hcl
  rw [Encoding.clauseNumbers, Finset.length_sort]
  exact Finset.card_image_le.trans (x.2.2 C hC)

theorem decCode_literalCode {v : ℕ} (l : SAT.Literal (Fin v)) :
    decCode (Encoding.literalCode l) = (wv l.variable.val, l.positive) := by
  rcases l with ⟨⟨i, hi⟩, b⟩
  have h0 : (2 * i + 0) / 2 = i := by omega
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h0' : (2 * i + 0) % 2 = 0 := by omega
  have h1' : (2 * i + 1) % 2 = 1 := by omega
  cases b <;> simp only [decCode, Encoding.literalCode, Bool.false_eq_true, if_false,
    if_true, h0, h1, h0', h1'] <;> rfl

theorem mem_instToCNF {x : Inst} {c : Clause ℕ} :
    c ∈ instToCNF x ↔ ∃ C ∈ x.2.1, c = (Encoding.clauseNumbers C).map decCode := by
  simp only [instToCNF, List.mem_map, Encoding.cnfNumbers, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩; exact ⟨C, hC, rfl⟩
  · rintro ⟨C, hC, rfl⟩; exact ⟨_, ⟨C, hC, rfl⟩, rfl⟩

theorem mem_decClause {v : ℕ} {C : SAT.Clause (Fin v)} {p : Literal ℕ} :
    p ∈ (Encoding.clauseNumbers C).map decCode ↔
      ∃ l ∈ C, p = (wv l.variable.val, l.positive) := by
  simp only [List.mem_map, Encoding.clauseNumbers, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, decCode_literalCode l⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨_, ⟨l, hl, rfl⟩, decCode_literalCode l⟩

/-- Decoding preserves satisfiability. -/
theorem instToCNF_sat_iff (x : Inst) : (instToCNF x).Satisfiable ↔ SAT.Satisfiable x.2.1 := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ (wv i.val), ?_⟩
    simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true] at hσ
    refine decide_eq_true fun C hC => decide_eq_true ?_
    obtain ⟨p, hp, hev⟩ := hσ _ (mem_instToCNF.mpr ⟨C, hC, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := mem_decClause.mp hp
    exact ⟨l, hl, by simpa [SAT.Literal.eval, Literal.eval] using hev⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun m => if h : ∃ i : Fin x.1, wv i.val = m then a h.choose else false, ?_⟩
    simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true]
    intro c hc
    obtain ⟨C, hC, rfl⟩ := mem_instToCNF.mp hc
    obtain ⟨l, hl, hev⟩ := of_decide_eq_true (of_decide_eq_true ha C hC)
    refine ⟨_, mem_decClause.mpr ⟨l, hl, rfl⟩, ?_⟩
    have hex : ∃ i : Fin x.1, wv i.val = wv l.variable.val := ⟨l.variable, rfl⟩
    have hch : hex.choose = l.variable := Fin.ext (wv_injective hex.choose_spec)
    simp only [Literal.eval, dif_pos hex, hch]
    simpa [SAT.Literal.eval] using hev

/-- There are at most `v` decoded variables. -/
theorem instToCNF_numVars_le (x : Inst) : (instToCNF x).numVars ≤ x.1 := by
  rw [CNF.numVars]
  refine (Finset.card_le_card (t := (Finset.range x.1).image wv) fun n hn => ?_).trans
    (Finset.card_image_le.trans (Finset.card_range _).le)
  obtain ⟨c, hc, b, hnb⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hn)
  obtain ⟨C, _, rfl⟩ := mem_instToCNF.mp hc
  obtain ⟨l, _, hl⟩ := mem_decClause.mp hnb
  simp only [Prod.mk.injEq] at hl
  exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr l.variable.isLt, hl.1.symm⟩

/-! ### The parsing transducer

Phases: header `H`, outer list `O`, outer frame (tag `F1` / payload `F2`), end `E`; inner list
`I0`, number frame (tag `J1` / payload `J2`), inner end `IE`; plus the parity of the unary code.
Every input bit emits at most ten output bits. -/

inductive OPh | H | O | F1 | F2 | E
  deriving DecidableEq, Fintype

inductive IPh | I0 | J1 | J2 | IE
  deriving DecidableEq, Fintype

abbrev TSt := OPh × IPh × Bool

/-- An inner-frame bit `z` written twice delimited. -/
def eb (z : Bool) : List Bool := [true, true, true, z]

/-- One binary digit `1` of a renamed variable, as delimited output. -/
def unitOut : List Bool := eb true ++ eb true

def innerStep : IPh → Bool → Bool → IPh × Bool × List Bool
  | .I0, _, true => (.J1, false, unitOut)
  | .I0, p, false => (.IE, p, [])
  | .J1, p, true => (.J2, p, [])
  | .J1, p, false => (.I0, p, eb false ++ eb p ++ [true, false])
  | .J2, p, true => (.J1, !p, if p then unitOut else [])
  | .J2, p, false => (.J1, p, [])
  | .IE, p, _ => (.IE, p, [])

def tstep : TSt → Bool → TSt × List Bool
  | (.H, i, p), true => ((.H, i, p), [])
  | (.H, i, p), false => ((.O, i, p), [])
  | (.O, _, _), true => ((.F1, .I0, false), [])
  | (.O, i, p), false => ((.E, i, p), [])
  | (.F1, i, p), true => ((.F2, i, p), [])
  | (.F1, i, p), false => ((.O, i, p), [false])
  | (.F2, i, p), c => ((.F1, (innerStep i p c).1, (innerStep i p c).2.1), (innerStep i p c).2.2)
  | (.E, i, p), _ => ((.E, i, p), [])

def tfold (st : TSt × List Bool) (b : Bool) : TSt × List Bool :=
  ((tstep st.1 b).1, st.2 ++ (tstep st.1 b).2)

/-- The parser: OpenAI's word to cslib's `encCNF` word. -/
def parse (w : List Bool) : List Bool := (w.foldl tfold ((.H, .I0, false), [])).2

/-- Each bit of `y` tagged by `true`. -/
def wrap (y : List Bool) : List Bool := y.flatMap fun c => [true, c]

def four : List Bool := [true, true, true, true]

def litOut (n : ℕ) : List Bool :=
  unitOut ++ (List.replicate (n / 2) unitOut).flatten ++
    (eb false ++ eb (n % 2 == 1) ++ [true, false])

def clauseOut (cl : List ℕ) : List Bool := cl.flatMap litOut ++ [false]

theorem delimit_eq_wrap (y : List Bool) : Cslib.Encoding.delimit y = wrap y ++ [false] := rfl

theorem wrap_append (a b : List Bool) : wrap (a ++ b) = wrap a ++ wrap b := by
  simp [wrap, List.flatMap_append]

theorem wrap_replicate (k : ℕ) (y : List Bool) :
    wrap (List.replicate k y).flatten = (List.replicate k (wrap y)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, wrap_append, ih]; rfl

theorem wrap_cons (b : Bool) (y : List Bool) : wrap (b :: y) = [true, b] ++ wrap y := by
  simp [wrap]

theorem wrap_rep (n : ℕ) (b : Bool) :
    wrap (List.replicate n b) = (List.replicate n [true, b]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, wrap_cons, ih, List.replicate_succ, List.flatten_cons]

theorem ww_rep (k : ℕ) :
    wrap (wrap (List.replicate k [true, true]).flatten) = (List.replicate k unitOut).flatten := by
  rw [wrap_replicate, wrap_replicate]; rfl

theorem fold_header (v : ℕ) (i : IPh) (p : Bool) (acc : List Bool) :
    (List.replicate v true ++ [false]).foldl tfold ((.H, i, p), acc) = ((.O, i, p), acc) := by
  induction v with
  | zero => simp [tfold, tstep]
  | succ v ih => simp only [List.replicate_succ, List.cons_append, List.foldl_cons]; simpa [tfold, tstep] using ih

theorem fold_ones (m : ℕ) (par : Bool) (acc : List Bool) :
    (List.replicate m four).flatten.foldl tfold ((.F1, .J1, par), acc) =
      ((.F1, .J1, ((par.toNat + m) % 2 == 1)),
        acc ++ (List.replicate ((par.toNat + m) / 2) unitOut).flatten) := by
  induction m generalizing par acc with
  | zero => cases par <;> simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append]
    have h4 : four.foldl tfold ((.F1, .J1, par), acc) =
        ((.F1, .J1, !par), acc ++ if par then unitOut else []) := by
      cases par <;> simp [four, tfold, tstep, innerStep]
    rw [h4, ih]
    cases par
    · have e1 : true.toNat + m = false.toNat + (m + 1) := by simp [Bool.toNat]; omega
      simp only [Bool.not_false, Bool.false_eq_true, if_false, List.append_nil]
      rw [e1]
    · have e2 : (false.toNat + m) % 2 = (true.toNat + (m + 1)) % 2 := by simp [Bool.toNat]; omega
      have e3 : (true.toNat + (m + 1)) / 2 = (false.toNat + m) / 2 + 1 := by
        simp [Bool.toNat]; omega
      simp only [Bool.not_true, if_true]
      rw [e2, e3, List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem lit_input (n : ℕ) :
    wrap (true :: Cslib.Encoding.delimit (Encoding.encodeNat n)) =
      [true, true] ++ (List.replicate n four).flatten ++ ([true, true, true, false] ++ [true, false]) := by
  rw [wrap_cons, delimit_eq_wrap, Encoding.encodeNat]
  simp only [wrap_append, wrap_rep, wrap_replicate, List.append_assoc]
  rfl

theorem fold_lit (n : ℕ) (p : Bool) (acc : List Bool) :
    (wrap (true :: Cslib.Encoding.delimit (Encoding.encodeNat n))).foldl tfold ((.F1, .I0, p), acc) =
      ((.F1, .I0, (n % 2 == 1)), acc ++ litOut n) := by
  rw [lit_input]
  simp only [List.foldl_append]
  have h1 : [true, true].foldl tfold ((.F1, .I0, p), acc) = ((.F1, .J1, false), acc ++ unitOut) := by
    simp [tfold, tstep, innerStep]
  rw [h1, fold_ones]
  simp [tfold, tstep, innerStep, litOut, List.append_assoc]

theorem fold_lits (cl : List ℕ) (p : Bool) (acc : List Bool) :
    ∃ q, (cl.flatMap fun n => wrap (true :: Cslib.Encoding.delimit (Encoding.encodeNat n))).foldl
      tfold ((.F1, .I0, p), acc) = ((.F1, .I0, q), acc ++ cl.flatMap litOut) := by
  induction cl generalizing p acc with
  | nil => exact ⟨p, by simp⟩
  | cons n cl ih =>
    obtain ⟨q, hq⟩ := ih (n % 2 == 1) (acc ++ litOut n)
    refine ⟨q, ?_⟩
    rw [List.flatMap_cons, List.foldl_append, fold_lit, hq]
    simp [List.append_assoc]

theorem fold_clause (cl : List ℕ) (i : IPh) (p : Bool) (acc : List Bool) :
    ∃ q, (true :: Cslib.Encoding.delimit (Encoding.encodeList Encoding.encodeNat cl)).foldl tfold
      ((.O, i, p), acc) = ((.O, .IE, q), acc ++ clauseOut cl) := by
  rw [delimit_eq_wrap, encodeList_eq, wrap_append]
  have hw : wrap (cl.flatMap fun n => true :: Cslib.Encoding.delimit (Encoding.encodeNat n)) =
      cl.flatMap fun n => wrap (true :: Cslib.Encoding.delimit (Encoding.encodeNat n)) := by
    unfold wrap; rw [List.flatMap_assoc]
  obtain ⟨q, hq⟩ := fold_lits cl false acc
  refine ⟨q, ?_⟩
  rw [List.foldl_cons, List.foldl_append, List.foldl_append, hw]
  have h0 : tfold ((.O, i, p), acc) true = ((.F1, .I0, false), acc) := by simp [tfold, tstep]
  rw [h0, hq]
  simp [tfold, tstep, innerStep, wrap, clauseOut, List.append_assoc]

theorem fold_list (nums : List (List ℕ)) (i : IPh) (p : Bool) (acc : List Bool) :
    ∃ i' q, (nums.flatMap fun cl =>
      true :: Cslib.Encoding.delimit (Encoding.encodeList Encoding.encodeNat cl)).foldl tfold
        ((.O, i, p), acc) = ((.O, i', q), acc ++ nums.flatMap clauseOut) := by
  induction nums generalizing i p acc with
  | nil => exact ⟨i, p, by simp⟩
  | cons cl nums ih =>
    obtain ⟨q, hq⟩ := fold_clause cl i p acc
    obtain ⟨i', q', hq'⟩ := ih .IE q (acc ++ clauseOut cl)
    refine ⟨i', q', ?_⟩
    rw [List.flatMap_cons, List.foldl_append, hq, hq']
    simp [List.append_assoc]

theorem encLit_decCode (n : ℕ) : encProd encNat encBool (decCode n) =
    (List.replicate (n / 2 + 1) [true, true]).flatten ++ [false] ++ [n % 2 == 1] := by
  change Cslib.Encoding.delimit (wv (n / 2)).bits ++ [n % 2 == 1] = _
  rw [bits_wv, delimit_eq_wrap, wrap_rep]

theorem litOut_eq (n : ℕ) :
    litOut n = wrap (Cslib.Encoding.delimit (encProd encNat encBool (decCode n))) := by
  rw [encLit_decCode, delimit_eq_wrap, wrap_append, wrap_append, wrap_append, wrap_append,
    wrap_append, ww_rep, litOut, List.replicate_succ, List.flatten_cons]
  simp [wrap, unitOut, eb, List.append_assoc]

theorem parse_correct (x : Inst) : parse (Inst.enc x) = encCNF (instToCNF x) := by
  change parse (Encoding.encodeCNF x.2.1) = _
  rw [parse, Encoding.encodeCNF, Encoding.encodeCNFBody, Encoding.encodeNat, encodeList_eq,
    List.foldl_append, fold_header]
  obtain ⟨i', q, hq⟩ := fold_list (Encoding.cnfNumbers x.2.1) .I0 false []
  rw [List.foldl_append, hq]
  simp only [tfold, tstep, List.foldl_cons, List.foldl_nil, List.append_nil, List.nil_append]
  change _ = (instToCNF x).flatMap
    (Cslib.Encoding.delimit ∘ encList (encProd encNat encBool))
  rw [instToCNF, List.flatMap_map]
  apply List.flatMap_congr
  intro cl _
  change clauseOut cl = Cslib.Encoding.delimit
    ((cl.map decCode).flatMap (Cslib.Encoding.delimit ∘ encProd encNat encBool))
  rw [clauseOut, delimit_eq_wrap, List.flatMap_map]
  congr 1
  unfold wrap
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro n _
  rw [litOut_eq]; rfl

theorem tstep_out_length (s : TSt) (b : Bool) : (tstep s b).2.length ≤ 10 := by
  rcases s with ⟨o, i, p⟩
  cases o <;> cases i <;> cases p <;> cases b <;> simp [tstep, innerStep, eb, unitOut]

open Turing.MultiTapeTM.ComputableInPolyTime in
theorem parse_polyTime : ComputableInPolyTime parse encBits encBits := by
  have hq : ComputableInPolyTime (fun p : (TSt × List Bool) × Bool => (p.1.1, p.2))
      (encPair (encPair (encFinite TSt) encBits) encBool) (encPair (encFinite TSt) encBool) :=
    ((fst (encFinite TSt) encBits).comp (fst _ encBool)).prod (snd _ encBool)
  have h1 := (ComputableInPolyTime.of_finite (fun q : TSt × Bool => (tstep q.1 q.2).1)
    (encIn := encPair (encFinite TSt) encBool) (encOut := encFinite TSt)).comp hq
  have h2 := (ComputableInPolyTime.of_finite (fun q : TSt × Bool => (tstep q.1 q.2).2)
    (encIn := encPair (encFinite TSt) encBool) (encOut := encBits)).comp hq
  have hacc := (snd (encFinite TSt) encBits).comp (fst (encPair (encFinite TSt) encBits) encBool)
  have hstep : ComputableInPolyTime (fun p : (TSt × List Bool) × Bool => tfold p.1 p.2)
      (encPair (encPair (encFinite TSt) encBits) encBool) (encPair (encFinite TSt) encBits) :=
    h1.prod (bitsAppend hacc h2)
  have hfold := foldl_of_bounded_growth (encIn := encBits) (encL := encBits) (encA := encBool)
    (encB := encPair (encFinite TSt) encBits) (list := fun w => w)
    (init := fun _ => (((.H, .I0, false) : TSt), ([] : List Bool))) (step := tfold)
    (id') (const _) hstep (growth := 2 * Nat.card TSt + 12) (fun st b => by
      have h1 := length_encFinite_lt (tfold st b).1
      have h2 := tstep_out_length st.1 b
      have h3 : ∀ l : List Bool, (encBits l).length = l.length := fun _ => rfl
      simp only [length_encPair, tfold, h3, List.length_append] at *
      omega)
  exact (snd (encFinite TSt) encBits).comp hfold

theorem instToCNF_polyTime : ComputableInPolyTime instToCNF Inst.enc encCNF :=
  (parse_polyTime.comp (ComputableInPolyTime.of_eq (f := fun x : Inst => Inst.enc x)
    (encOut := encBits) fun _ => rfl)).of_enc_eq fun x => (parse_correct x).symm

theorem rpow_succ_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ℕ) :
    ((v : ℝ) + 1) ^ p ≤ (v : ℝ) ^ p + 1 := by
  have h := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_add_rpow (v : NNReal) 1 hp0 hp1)
  simpa [NNReal.coe_rpow] using h

/-- Converting cslib's bound `c (2^{C (v+1)^p} (n+1)^e) + c` into OpenAI's form. -/
theorem bound_conv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v n t c C e : ℕ) (hn : 1 ≤ n)
    (ht : (t : ℝ) ≤ c * ((2 : ℝ) ^ (C * ((v : ℝ) + 1) ^ p) * ((n : ℝ) + 1) ^ e) + c) :
    ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ p) *
      ((1 + v + n : ℕ) : ℝ) ^ (e + (c * 2 ^ C + c + 1)) := by
  set K := c * 2 ^ C + c + 1
  set X : ℝ := (2 : ℝ) ^ (C * (v : ℝ) ^ p)
  set Y : ℝ := ((1 + v + n : ℕ) : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hY2 : (2 : ℝ) ≤ Y := by simp only [Y]; push_cast; linarith [(Nat.cast_nonneg v : (0:ℝ) ≤ v)]
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hnY : (n : ℝ) + 1 ≤ Y := by simp only [Y]; push_cast; linarith [(Nat.cast_nonneg v : (0:ℝ) ≤ v)]
  have h2 : (2 : ℝ) ^ (C * ((v : ℝ) + 1) ^ p) ≤ 2 ^ C * X := by
    rw [show (2 : ℝ) ^ C * X = (2 : ℝ) ^ ((C : ℝ) * 1 + C * (v : ℝ) ^ p) by
      rw [Real.rpow_add (by norm_num), mul_one, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [rpow_succ_le hp0 hp1 v, (Nat.cast_nonneg C : (0:ℝ) ≤ C)])
  have hYe : ((n : ℝ) + 1) ^ e ≤ Y ^ e := pow_le_pow_left₀ (by positivity) hnY e
  have hXYe : 1 ≤ X * Y ^ e := one_le_mul_of_one_le_of_one_le hX (one_le_pow₀ hY1)
  have hKY : (K : ℝ) ≤ Y ^ K := by
    have h1 : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
    exact h1.le.trans (pow_le_pow_left₀ (by norm_num) hY2 K)
  have hstep : (t : ℝ) + 1 ≤ K * (X * Y ^ e) := by
    have hc := (Nat.cast_nonneg c : (0:ℝ) ≤ c)
    have hA : (c : ℝ) * ((2 : ℝ) ^ (C * ((v : ℝ) + 1) ^ p) * ((n : ℝ) + 1) ^ e) ≤
        (c * 2 ^ C : ℝ) * (X * Y ^ e) := by
      calc _ ≤ (c : ℝ) * ((2 ^ C * X) * Y ^ e) := by gcongr
        _ = _ := by ring
    simp only [K]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hXYe hc]
  calc ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    _ ≤ K * (X * Y ^ e) := hstep
    _ ≤ Y ^ K * (X * Y ^ e) := mul_le_mul_of_nonneg_right hKY (by positivity)
    _ = X * Y ^ (e + K) := by rw [pow_add]; ring

/-- The encoding of an OpenAI instance has at least two bits (header and body terminators). -/
theorem two_le_length_enc (x : Inst) : 2 ≤ (Inst.enc x).length := by
  change 2 ≤ (Encoding.encodeCNF x.2.1).length
  simp only [Encoding.encodeCNF, Encoding.encodeNat, Encoding.encodeCNFBody, List.length_append,
    List.length_replicate, List.length_singleton]
  have : 1 ≤ (Encoding.encodeList (Encoding.encodeList Encoding.encodeNat)
      (Encoding.cnfNumbers x.2.1)).length := by
    cases Encoding.cnfNumbers x.2.1 <;> simp [Encoding.encodeList]
  omega

theorem oai_imp_cslib :
    OAI.Computability.MultitapeWeakETH.WeakETH → Cslib.Complexity.WeakETH := by
  intro hOAI p hp0 hp1 hdec
  have hB := DecidableInPowerExpTime.of_polyTime_reduction (b := 1) (A := InstSAT) (B := KSAT 3)
    (μA := fun x : Inst => x.1) instToCNF_polyTime
    (fun x => ⟨fun h => ⟨instToCNF_width x, (instToCNF_sat_iff x).mpr h⟩,
      fun h => (instToCNF_sat_iff x).mp h.2⟩)
    (K := 0) (fun x => by
      have := instToCNF_numVars_le x
      simp only [Real.rpow_one]; push_cast
      have : ((instToCNF x).numVars : ℝ) ≤ x.1 := by exact_mod_cast this
      linarith) zero_le_one hp0.le hdec
  rw [one_mul] at hB
  obtain ⟨C, e, hT⟩ := hB
  obtain ⟨g, hg, c, t, s, ht, hcomp⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hT
  obtain ⟨M, hM⟩ := cslib_to_oai_sim Inst.enc g t s hcomp
  refine hOAI ⟨1 - p, C, e + (c * 2 ^ C + c + 1), M, by linarith, by linarith, ?_⟩
  intro v F hw
  let x : Inst := ⟨v, F, hw⟩
  have hgx : g x = satAnswer v F := by
    have := hg x
    simp only [InstSAT, Set.mem_setOf_eq] at this
    simp only [satAnswer]
    cases hgv : g x <;> simp_all [x]
  refine ⟨t x + 1, hgx ▸ hM x, ?_⟩
  have hb := bound_conv hp0.le hp1.le v (Encoding.encodeCNF F).length (t x) c C e
    (by have := two_le_length_enc x; exact le_trans (by norm_num) this) (by exact ht x)
  rw [sub_sub_cancel]
  exact hb

end WeakETHSquare.OAIImpCslib

/-! ## Edges 3–4: the site's statement and SH

* `site_imp_SH` is a composition, taking `site_imp_oai` (borkchop/weak-eth-bridge C2c, being
  ported to v4.37 by the Palomar session) as a hypothesis.
* `SH_imp_site` is proved by contrapositive. A site decider is moved into cslib time by the
  general-clock bridge (`site_timeO`), its clock `C · 2^{L^{1-ε}}` is put in power-exponential
  form (`site_powerExp`), and `toSite` reduces cslib `KSAT 3` to it with blowup exponent `1 + ε/2`
  (`toSite_size`, from `log x ≤ x^δ / δ`). Then `SH_iff_KSAT` applies at power
  `(1 + ε/2)(1 - ε) < 1`.
* `tm2_finitize` comes from Monteverde's `Finitize.lean` (Will Binns, wbnns/monteverde@3fcade91,
  Apache-2.0; cf. cslib-frontier issue #7942), ported in `WeakETHSquare/Finitize.lean` with a
  general-time corollary.
* This file is a `module` so that it can `import all Batteries.Data.List.Basic`: on v4.37
  `List.toChunks` is not exposed, and `decode3CNF` needs its auxiliary `go`. -/

namespace WeakETHSquare.SiteSH

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open OMA.S_weak_exponential_time_hypothesis

theorem site_imp_SH
    (site_imp_oai : SiteWeakETH → OAI.Computability.MultitapeWeakETH.WeakETH) :
    SiteWeakETH → SH :=
  fun h => SH_iff_WeakETH.mpr (WeakETHSquare.OAIImpCslib.oai_imp_cslib (site_imp_oai h))

/-- Every Mathlib time-bounded TM2 computation has an equivalent one, with the same clock, whose
stack alphabets are all finite (Monteverde's `Finitize`, cf. cslib-frontier issue #7942). -/
theorem tm2_finitize {α β Γ₀ Γ₁ : Type} {ea : α → List Γ₀} {eb : β → List Γ₁} {f : α → β}
    [Fintype Γ₁] (h : Turing.TM2ComputableInTime ea eb f) :
    ∃ h' : Turing.TM2ComputableInTime ea eb f, (∀ k, Finite (h'.tm.Γ k)) ∧ h'.time = h.time :=
  Monteverde.TM2ComputableInTime.exists_finite h

/-! ### The site encoding of cslib formulas

`chunkL` through `toChunks_eq` are from borkchop/weak-eth-bridge@676307b `WeakETHBridge.lean`
(Apache-2.0), unchanged. -/

/-- Splitting into blocks of `m`, without arrays. -/
def chunkL {α : Type} (m : ℕ) (l : List α) : List (List α) :=
  (List.range ((l.length + m - 1) / m)).map fun i => (l.drop (i * m)).take m

theorem chunkL_single {α : Type} (m : ℕ) (a : List α) (h1 : 1 ≤ a.length) (h2 : a.length ≤ m) :
    chunkL m a = [a] := by
  unfold chunkL
  have : (a.length + m - 1) / m = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [this]; simp [List.take_of_length_le h2]

theorem chunkL_cons {α : Type} (m : ℕ) (a r : List α) (ha : a.length = m) (hm : 0 < m) :
    chunkL m (a ++ r) = a :: chunkL m r := by
  unfold chunkL
  have hk : (a.length + r.length + m - 1) / m = (r.length + m - 1) / m + 1 := by
    rw [ha]
    have : m + r.length + m - 1 = (r.length + m - 1) + m * 1 := by omega
    rw [this, Nat.add_mul_div_left _ _ hm]
  rw [List.length_append, hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [← ha]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← ha, List.drop_left]

private theorem go_eq {α : Type} (m : ℕ) (hm : 0 < m) : ∀ (xs : List α) (a : Array α) (b : Array (List α)),
    1 ≤ a.size → a.size ≤ m →
    List.toChunks.go m xs a b = b.toList ++ chunkL m (a.toList ++ xs) := by
  intro xs
  induction xs with
  | nil =>
    intro a b h1 h2
    simp only [List.toChunks.go, Array.toList_push, List.append_nil]
    rw [chunkL_single m a.toList (by simpa using h1) (by simpa using h2)]
  | cons x xs ih =>
    intro a b h1 h2
    simp only [List.toChunks.go]
    split
    · next h =>
      have hs : a.size = m := by simpa using h
      rw [ih _ _ (by simp) (by simp; omega)]
      have : a.toList ++ x :: xs = a.toList ++ ([x] ++ xs) := rfl
      rw [this, chunkL_cons m a.toList _ (by simpa using hs) hm]
      simp
    · next h =>
      have hne : a.size ≠ m := by simpa using h
      have hlt : a.size < m := by omega
      rw [ih _ _ (by simp) (by simpa using hlt)]
      simp

theorem toChunks_eq {α : Type} (m : ℕ) (hm : 0 < m) (l : List α) : l.toChunks m = chunkL m l := by
  cases l with
  | nil =>
    simp [List.toChunks, chunkL, hm]
  | cons x xs =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show List.toChunks.go (k + 1) xs #[x] #[] = _
    rw [go_eq (k + 1) hm xs #[x] #[] (by simp) (by simp)]
    simp

theorem chunkL_nil {α : Type} (m : ℕ) (hm : 0 < m) : chunkL m ([] : List α) = [] := by
  simp [chunkL, Nat.div_eq_of_lt (show m - 1 < m by omega)]

theorem toChunks_flatten {α : Type} (m : ℕ) (hm : 0 < m) (L : List (List α))
    (h : ∀ c ∈ L, c.length = m) : L.flatten.toChunks m = L := by
  rw [toChunks_eq m hm]
  induction L with
  | nil => exact chunkL_nil m hm
  | cons c L ih =>
    rw [List.flatten_cons, chunkL_cons m c _ (h c (by simp)) hm,
      ih fun d hd => h d (by simp [hd])]

/-- The `w`-bit big-endian code of `i`. -/
def beBits (w i : ℕ) : List Bool := (List.range w).reverse.map fun j => i.testBit j

theorem beBits_succ (w i : ℕ) : beBits (w + 1) i = i.testBit w :: beBits w i := by
  simp [beBits, List.range_succ]

theorem length_beBits (w i : ℕ) : (beBits w i).length = w := by simp [beBits]

theorem foldl_beBits (w i acc : ℕ) :
    (beBits w i).foldl (fun acc b => 2 * acc + if b then 1 else 0) acc = acc * 2 ^ w + i % 2 ^ w := by
  induction w generalizing acc with
  | zero => simp [beBits, Nat.mod_one]
  | succ w ih =>
    rw [beBits_succ, List.foldl_cons, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have h2 : i / 2 ^ w % 2 = 0 ∨ i / 2 ^ w % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases h2 with h2 | h2 <;> simp [h2, pow_succ] <;> ring

theorem bitsToNat_beBits {w i : ℕ} (h : i < 2 ^ w) : bitsToNat (beBits w i) = i := by
  unfold bitsToNat
  rw [foldl_beBits, Nat.mod_eq_of_lt h]; simp

/-- Pad a clause of one to three literals to exactly three, by repetition. -/
def pad3 (c : Clause ℕ) : Clause ℕ := (c ++ c ++ c).take 3

theorem length_pad3 {c : Clause ℕ} (h1 : c ≠ []) (h3 : c.length ≤ 3) : (pad3 c).length = 3 := by
  have : 1 ≤ c.length := List.length_pos_iff.mpr h1
  rw [pad3, List.length_take, List.length_append, List.length_append]; omega

theorem mem_pad3 {c : Clause ℕ} (h3 : c.length ≤ 3) {l : Literal ℕ} : l ∈ pad3 c ↔ l ∈ c := by
  constructor
  · intro h
    have := List.mem_of_mem_take h
    simp only [List.mem_append, or_self] at this; exact this
  · intro h
    rw [pad3, List.append_assoc, List.take_append, List.take_of_length_le h3]
    exact List.mem_append_left _ h

/-- Clauses of width one to three. -/
def siteValid (φ : CNF ℕ) : Bool := φ.all fun c => decide (c.length ≤ 3) && !c.isEmpty

/-- The index width: the binary length of the number of variables. -/
def siteW (φ : CNF ℕ) : ℕ := (Nat.bits φ.distinctVars.length).length

def litChunk (w : ℕ) (L : List ℕ) (l : Literal ℕ) : List Bool := l.2 :: beBits w (L.idxOf l.1)

def siteBody (φ : CNF ℕ) : List Bool :=
  φ.flatMap fun c => (pad3 c).flatMap (litChunk (siteW φ) φ.distinctVars)

/-- `(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)` with zero-bit indices. -/
def unsatWord : List Bool := [false, true, true, true, false, false, false]

/-- The reduction to the site's encoding. -/
def toSite (φ : CNF ℕ) : List Bool :=
  if siteValid φ then List.replicate (siteW φ) true ++ false :: siteBody φ else unsatWord

theorem readUnary_rep (w : ℕ) (rest : List Bool) :
    readUnary (List.replicate w true ++ false :: rest) = some (w, rest) := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, readUnary, ih]

theorem siteValid_iff (φ : CNF ℕ) : siteValid φ = true ↔ ∀ c ∈ φ, c.length ≤ 3 ∧ c ≠ [] := by
  simp [siteValid, List.isEmpty_iff]

theorem unsatWord_not : ¬ ThreeSAT unsatWord := by
  rintro ⟨F, hF, a, ha⟩
  have hdec : decode3CNF unsatWord =
      some [[(true, 0), (true, 0), (true, 0)], [(false, 0), (false, 0), (false, 0)]] := by decide
  rw [hdec, Option.some.injEq] at hF
  subst hF
  obtain ⟨l1, h1, e1⟩ := ha [(true, 0), (true, 0), (true, 0)] (by simp)
  obtain ⟨l2, h2, e2⟩ := ha [(false, 0), (false, 0), (false, 0)] (by simp)
  simp at h1 h2
  subst h1; subst h2
  simp at e1 e2; rw [e1] at e2; exact Bool.noConfusion e2

theorem decode_toSite (φ : CNF ℕ) (hv : siteValid φ = true) :
    decode3CNF (toSite φ) = some (φ.map fun c =>
      (pad3 c).map fun l => (l.2, φ.distinctVars.idxOf l.1)) := by
  have hv' := (siteValid_iff φ).mp hv
  set W := siteW φ with hW
  set L := φ.distinctVars with hL
  set chunks := φ.flatMap fun c => (pad3 c).map (litChunk W L) with hchunks
  have hbody : siteBody φ = chunks.flatten := by
    simp only [siteBody, chunks, ← hW, ← hL]
    generalize φ = ψ
    induction ψ with
    | nil => rfl
    | cons c ψ ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatten_append, ih]
      rfl
  have hlen : ∀ ch ∈ chunks, ch.length = W + 1 := by
    intro ch hch
    simp only [chunks, List.mem_flatMap, List.mem_map] at hch
    obtain ⟨_, _, l, _, rfl⟩ := hch
    simp [litChunk, length_beBits, Nat.add_comm]
  have hcount : chunks.length = 3 * φ.length := by
    simp only [chunks, List.length_flatMap, List.length_map]
    have : φ.map (fun a => (pad3 a).length) = φ.map (fun _ => 3) :=
      List.map_congr_left fun c hc => length_pad3 (hv' c hc).2 (hv' c hc).1
    rw [this]; simp [mul_comm]
  have hidx : ∀ c ∈ φ, ∀ l ∈ pad3 c, L.idxOf l.1 < 2 ^ W := by
    intro c hc l hl
    have hx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, (mem_pad3 (hv' c hc).1).mp hl⟩
    have h1 := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hx)
    have h2 := Nat.lt_size_self L.length
    rw [← Nat.size_eq_bits_len] at h2
    exact h1.trans h2
  have hlits : chunks.map (fun ch => (ch.headD false, bitsToNat ch.tail)) =
      (φ.map fun c => (pad3 c).map fun l => (l.2, L.idxOf l.1)).flatten := by
    rw [show chunks = (φ.map fun c => (pad3 c).map (litChunk W L)).flatten by
      simp [chunks, List.flatMap_def], List.map_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    simp only [Function.comp_apply, List.map_map]
    apply List.map_congr_left
    intro l hl
    simp [litChunk, bitsToNat_beBits (hidx c hc l hl)]
  rw [toSite, if_pos hv]
  unfold decode3CNF
  rw [readUnary_rep]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [hbody, toChunks_flatten (W + 1) (by omega) chunks hlen]
  by_cases hφ : φ = []
  · subst hφ; simp [chunks]
  · have hne : chunks.flatten ≠ [] := by
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hφ
      intro h
      have hpad := length_pad3 (hv' c hc).2 (hv' c hc).1
      obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (show 0 < (pad3 c).length by omega)
      have hmem : litChunk W L l ∈ chunks := by
        simp only [chunks, List.mem_flatMap, List.mem_map]; exact ⟨c, hc, l, hl, rfl⟩
      have := List.flatten_eq_nil_iff.mp h _ hmem
      simp [litChunk] at this
    have hall : (chunks.all fun ch => ch.length == W + 1) = true := by
      simp only [List.all_eq_true, beq_iff_eq]; exact hlen
    rw [if_pos ⟨hne, hall, by rw [hcount]; simp⟩, hlits,
      toChunks_flatten 3 (by norm_num) _ (by
        intro d hd
        simp only [List.mem_map] at hd
        obtain ⟨c, hc, rfl⟩ := hd
        simpa using length_pad3 (hv' c hc).2 (hv' c hc).1)]

theorem toSite_spec (φ : CNF ℕ) : φ ∈ KSAT 3 ↔ ThreeSAT (toSite φ) := by
  by_cases hv : siteValid φ = true
  · have hv' := (siteValid_iff φ).mp hv
    constructor
    · rintro ⟨-, σ, hσ⟩
      refine ⟨_, decode_toSite φ hv, fun j => σ (φ.distinctVars.getD j 0), ?_⟩
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true] at hσ
      obtain ⟨l, hl, hev⟩ := hσ c hc
      refine ⟨(l.2, φ.distinctVars.idxOf l.1),
        List.mem_map.mpr ⟨l, (mem_pad3 (hv' c hc).1).mpr hl, rfl⟩, ?_⟩
      have hx : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
      have hlt := List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr hx)
      simp only [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
      simpa [Literal.eval] using hev
    · rintro ⟨F, hF, a, ha⟩
      rw [decode_toSite φ hv, Option.some.injEq] at hF
      subst hF
      refine ⟨fun c hc => (hv' c hc).1, fun x => a (φ.distinctVars.idxOf x), ?_⟩
      simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true]
      intro c hc
      obtain ⟨p, hp, hev⟩ := ha _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      exact ⟨l, (mem_pad3 (hv' c hc).1).mp hl, by simpa [Literal.eval] using hev⟩
  · rw [toSite, if_neg hv]
    refine iff_of_false ?_ unsatWord_not
    rintro ⟨hw, σ, hσ⟩
    have hnot : ¬ ∀ c ∈ φ, c.length ≤ 3 ∧ c ≠ [] := fun h => hv ((siteValid_iff φ).mpr h)
    push_neg at hnot
    obtain ⟨c, hc, hc'⟩ := hnot
    have hnil := hc' (hw c hc)
    subst hnil
    simp only [CNF.eval, List.all_eq_true] at hσ
    simpa [Clause.eval] using hσ [] hc

theorem length_toSite_le (φ : CNF ℕ) : (toSite φ).length ≤
    8 * (φ.numVars + φ.length + 1) * (Nat.log 2 (φ.numVars + φ.length + 1) + 1) := by
  set s := φ.numVars + φ.length
  set g := Nat.log 2 (s + 1)
  by_cases hv : siteValid φ = true
  · have hv' := (siteValid_iff φ).mp hv
    have hbody : (siteBody φ).length = 3 * (siteW φ + 1) * φ.length := by
      simp only [siteBody, List.length_flatMap]
      have : φ.map (fun c => ((pad3 c).map fun l =>
          (litChunk (siteW φ) φ.distinctVars l).length).sum) =
          φ.map (fun _ => 3 * (siteW φ + 1)) := by
        apply List.map_congr_left
        intro c hc
        have h3 := length_pad3 (hv' c hc).2 (hv' c hc).1
        have : (pad3 c).map (fun l => (litChunk (siteW φ) φ.distinctVars l).length) =
            (pad3 c).map (fun _ => siteW φ + 1) := List.map_congr_left fun l _ => by
          simp [litChunk, length_beBits, Nat.add_comm]
        rw [this]; simp [h3]; ring
      rw [this]; simp [mul_comm]
    have hW : siteW φ ≤ g + 1 := by
      rw [siteW, Nat.size_eq_bits_len, WeakETHSquare.CslibImpOAI.length_distinctVars]
      refine Nat.size_le.mpr ((Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _).trans_le ?_)
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.succ_le_succ (Nat.log_mono_right (by omega)))
    rw [toSite, if_pos hv, List.length_append, List.length_replicate, List.length_cons, hbody]
    have h1 : siteW φ + 1 + 3 * (siteW φ + 1) * φ.length =
        (siteW φ + 1) * (1 + 3 * φ.length) := by ring
    rw [show siteW φ + (3 * (siteW φ + 1) * φ.length + 1) =
      siteW φ + 1 + 3 * (siteW φ + 1) * φ.length by ring, h1]
    calc (siteW φ + 1) * (1 + 3 * φ.length) ≤ (2 * (g + 1)) * (4 * (s + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * (s + 1) * (g + 1) := by ring
  · rw [toSite, if_neg hv]
    have : 1 ≤ (s + 1) * (g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    simp only [unsatWord, List.length_cons, List.length_nil]
    nlinarith

section SitePoly

open Turing.MultiTapeTM.ComputableInPolyTime

local notation "encLit" => encProd encNat encBool
local notation "encCl" => encList (encProd encNat encBool)

theorem poly_distinctVars : ComputableInPolyTime CNF.distinctVars encCNF (encList encNat) :=
  Cslib.Complexity.SAT.computableInPolyTime_distinctVars

theorem poly_siteW : ComputableInPolyTime siteW encCNF encUnary :=
  length_bits.comp ((of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits)
    fun _ => rfl).comp (unary_to_binary.comp ((length_list encNat).comp poly_distinctVars)))

theorem poly_siteValid : ComputableInPolyTime siteValid encCNF encBool :=
  allWith (par := id) (list := id)
    (test := fun p : CNF ℕ × Clause ℕ => decide (p.2.length ≤ 3) && !p.2.isEmpty)
    (bool_and' (unary_le' ((length_list encLit).comp (snd encCNF encCl)) (const 3))
      (bool_not.comp ((listIsEmpty (encA := encLit) (encL := encCl)).comp (snd encCNF encCl))))
    (id') (id')

theorem poly_litChunk : ComputableInPolyTime
    (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => litChunk (siteW q.1.1) q.1.1.distinctVars q.2)
    (encPair (encPair encCNF encCl) encLit) encBits := by
  have hφ := (fst encCNF encCl).comp (fst (encPair encCNF encCl) encLit)
  have hl := snd (encPair encCNF encCl) encLit
  have hidx : ComputableInPolyTime
      (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.1.1.distinctVars.idxOf q.2.1)
      (encPair (encPair encCNF encCl) encLit) encNat :=
    unary_to_binary.comp (idxOfWithInput (poly_distinctVars.comp hφ) ((fst encNat encBool).comp hl))
  have hW := poly_siteW.comp hφ
  have hbit : ComputableInPolyTime
      (fun r : ((CNF ℕ × Clause ℕ) × Literal ℕ) × ℕ => (r.1.1.1.distinctVars.idxOf r.1.2.1).testBit r.2)
      (encPair (encPair (encPair encCNF encCl) encLit) encUnary) encBool :=
    binary_testBit (hidx.comp (fst _ encUnary)) (snd _ encUnary)
  have hbe : ComputableInPolyTime
      (fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => beBits (siteW q.1.1) (q.1.1.distinctVars.idxOf q.2.1))
      (encPair (encPair encCNF encCl) encLit) encBits :=
    (mapToBitsWithInput (f := fun q j => (q.1.1.distinctVars.idxOf q.2.1).testBit j)
      (listReverseWithInput (unary_range' hW)) hbit).of_enc_eq fun _ => rfl
  exact bitsCons ((snd encNat encBool).comp hl) hbe

theorem poly_pad3 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => pad3 p.2)
    (encPair encCNF encCl) encCl := by
  have hc := snd encCNF encCl
  exact listTakeWithInput (listAppend' (listAppend' hc hc) hc) (const 3)

theorem poly_siteBody : ComputableInPolyTime siteBody encCNF encBits :=
  flatMapToBitsWithInput (list := id)
    (f := fun (φ : CNF ℕ) c => (pad3 c).flatMap (litChunk (siteW φ) (CNF.distinctVars φ))) (id')
    (flatMapToBitsWithInput (list := fun p : CNF ℕ × Clause ℕ => pad3 p.2)
      (f := fun p l => litChunk (siteW p.1) (CNF.distinctVars p.1) l) poly_pad3 poly_litChunk)

theorem toSite_polyTime : ComputableInPolyTime toSite encCNF encBits :=
  ite' poly_siteValid
    (bitsAppend ((bitsReplicate true).comp poly_siteW) (bitsCons (const false) poly_siteBody))
    (const unsatWord)

end SitePoly

/-- The reduction from cslib formulas to the site's encoding. -/
theorem cnfToSite :
    ∃ red : CNF ℕ → List Bool, ComputableInPolyTime red encCNF encBits ∧
      (∀ φ, φ ∈ KSAT 3 ↔ ThreeSAT (red φ)) ∧
      ∃ K : ℕ, ∀ φ, (red φ).length ≤
        K * (φ.numVars + φ.length + 1) * (Nat.log 2 (φ.numVars + φ.length + 1) + 1) :=
  ⟨toSite, toSite_polyTime, toSite_spec, 8, length_toSite_le⟩

open Turing.MultiTapeTM.ComputableInPolyTime in
/-- A site decider with finite stack alphabets runs in cslib time polynomial in its clock. -/
theorem site_timeO (h : Turing.TM2ComputableInTime (id : List Bool → List Bool)
    Computability.encodeBool threeSATDec) [∀ k, Finite (h.tm.Γ k)] :
    ∃ k : ℕ, ComputableInTimeO threeSATDec encBits encBool
      fun w => ((h.time w.length + w.length + 1 : ℕ) : ℝ) ^ k := by
  have hinp : ComputableInPolyTime (fun w : List Bool => w.map h.inputAlphabet.invFun) encBits
      (encList (encFinite (h.tm.Γ h.tm.k₀))) :=
    (map (of_finite h.inputAlphabet.invFun (encIn := encBool))).comp bitsToList
  have hread : ComputableInPolyTime (fun o : List (h.tm.Γ h.tm.k₁) => o.map h.outputAlphabet)
      (encList (encFinite (h.tm.Γ h.tm.k₁))) encBits :=
    listToBits.comp (map (of_finite h.outputAlphabet (encOut := encBool)))
  exact Turing.TM2.computableInTimeO_of_outputsInTime h.tm hinp hread (fun w => h.time w.length)
    fun w => ⟨(Computability.encodeBool (threeSATDec w)).map h.outputAlphabet.invFun,
      by simp [Computability.encodeBool], ⟨h.outputsFun w⟩⟩

/-- The site clock `C · 2^{L^q}`, raised to a power, is a power-exponential bound. -/
theorem site_powerExp {T : ℕ → ℕ} {k : ℕ} {C q : ℝ} (hq : 0 ≤ q)
    (hT : ∀ L, (T L : ℝ) ≤ C * 2 ^ ((L : ℝ) ^ q))
    (h : ComputableInTimeO threeSATDec encBits encBool
      fun w => ((T w.length + w.length + 1 : ℕ) : ℝ) ^ k) :
    DecidableInPowerExpTime {w | ThreeSAT w} encBits List.length q := by
  refine ⟨k, k, decidableInTimeO_iff_exists_computableInTimeO.mpr ⟨threeSATDec,
    fun w => by simp [threeSATDec], h.mono ⌈(|C| + 1) ^ k⌉₊ (fun w => ?_) (fun w => by positivity)⟩⟩
  set L := w.length
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set X : ℝ := (2 : ℝ) ^ (((L : ℝ) + 1) ^ q) with hXdef
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hTX : (T L : ℝ) ≤ |C| * X := by
    refine (hT L).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow hL0 (by linarith) hq)) (abs_nonneg C)
  have hbase : ((T L + L + 1 : ℕ) : ℝ) ≤ (|C| + 1) * X * ((L : ℝ) + 1) := by
    push_cast
    have hC := abs_nonneg C
    nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ (L : ℝ) + 1),
      mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ (L : ℝ) + 1) (by positivity : (0:ℝ) ≤ |C| * X)]
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  have hXk : X ^ k = (2 : ℝ) ^ ((k : ℝ) * ((L : ℝ) + 1) ^ q) := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hceil : (|C| + 1) ^ k ≤ (⌈(|C| + 1) ^ k⌉₊ : ℝ) := Nat.le_ceil _
  calc ((T L + L + 1 : ℕ) : ℝ) ^ k ≤ ((|C| + 1) * X * ((L : ℝ) + 1)) ^ k := hpow
    _ = (|C| + 1) ^ k * (X ^ k * ((L : ℝ) + 1) ^ k) := by rw [mul_pow, mul_pow]; ring
    _ ≤ ⌈(|C| + 1) ^ k⌉₊ * (X ^ k * ((L : ℝ) + 1) ^ k) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ ≤ _ := by
        rw [hXk]
        have : ((encBits w).length : ℝ) = L := rfl
        rw [this]
        linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (⌈(|C| + 1) ^ k⌉₊ : ℝ))]

theorem natLog_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) ^ δ / (δ * Real.log 2) := by
  have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  have hr := Real.log_le_rpow_div (Nat.cast_nonneg n) hδ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  have : (Nat.log 2 n : ℝ) * Real.log 2 ≤ (n : ℝ) ^ δ / δ := hlog.trans hr
  have h' := mul_le_mul_of_nonneg_right this hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at h'
  linarith

/-- The site encoding has near-linear size: blowup exponent `1 + δ` for any `δ > 0`. -/
theorem toSite_size {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, ∀ φ : CNF ℕ,
    ((toSite φ).length + 1 : ℝ) ≤ (K + 1 : ℝ) * ((φ.numVars + φ.length : ℕ) + 1 : ℝ) ^ (1 + δ) := by
  set A : ℝ := 1 / (δ * Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by positivity
  refine ⟨⌈8 * A + 9⌉₊, fun φ => ?_⟩
  set s := φ.numVars + φ.length
  set x : ℝ := (s : ℝ) + 1
  have hx : 1 ≤ x := by simp only [x]; linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hlen : ((toSite φ).length : ℝ) ≤ 8 * x * ((Nat.log 2 (s + 1) : ℝ) + 1) := by
    have := length_toSite_le φ
    have h' : ((toSite φ).length : ℝ) ≤ ((8 * (s + 1) * (Nat.log 2 (s + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast this
    simpa [x] using h'
  have hlog : (Nat.log 2 (s + 1) : ℝ) ≤ A * x ^ δ := by
    have := natLog_le_rpow hδ (n := s + 1) (by omega)
    simp only [A, x]; push_cast at this ⊢
    rw [one_div_mul_eq_div]; exact this
  have hxx : x ^ (1 + δ) = x * x ^ δ := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hK : (8 * A + 9 : ℝ) ≤ (⌈8 * A + 9⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
  rw [hxx]
  push_cast
  calc ((toSite φ).length : ℝ) + 1 ≤ 8 * x * (A * x ^ δ + 1) + 1 := by nlinarith
    _ ≤ (8 * A + 9) * (x * x ^ δ) := by nlinarith [mul_le_mul_of_nonneg_left hxδ (by linarith : (0:ℝ) ≤ x)]
    _ ≤ ((⌈8 * A + 9⌉₊ : ℝ) + 1) * (x * x ^ δ) :=
        mul_le_mul_of_nonneg_right hK (by positivity)

theorem SH_imp_site : SH → SiteWeakETH := by
  intro hSH ε hε hε1 C ⟨h, hT⟩
  obtain ⟨h', hfin, htime⟩ := tm2_finitize h
  obtain ⟨k, hk⟩ := site_timeO h'
  have hB := site_powerExp (q := 1 - ε) (by linarith) (T := h'.time) (C := C)
    (fun L => by rw [htime]; exact hT L) hk
  obtain ⟨K, hK⟩ := toSite_size (δ := ε / 2) (by positivity)
  have hA := DecidableInPowerExpTime.of_polyTime_reduction (b := 1 + ε / 2)
    (A := KSAT 3) (B := {w | ThreeSAT w}) (μA := fun φ : CNF ℕ => φ.numVars + φ.length)
    (μB := List.length) toSite_polyTime (fun φ => toSite_spec φ) (K := K)
    (fun φ => by simpa using hK φ) (by positivity) (by linarith) hB
  exact (SH_iff_KSAT le_rfl).mp hSH ((1 + ε / 2) * (1 - ε)) (by nlinarith) (by nlinarith) hA

end WeakETHSquare.SiteSH

/-- **The site's statement is SH**, given the site-to-OpenAI bridge. -/
theorem WeakETHSquare.SiteSH.site_iff_SH
    (site_imp_oai : OMA.S_weak_exponential_time_hypothesis.SiteWeakETH →
      OAI.Computability.MultitapeWeakETH.WeakETH) :
    OMA.S_weak_exponential_time_hypothesis.SiteWeakETH ↔ Cslib.Complexity.SH :=
  ⟨WeakETHSquare.SiteSH.site_imp_SH site_imp_oai, WeakETHSquare.SiteSH.SH_imp_site⟩

/-- **cslib's Weak ETH is OpenAI's Weak ETH.** -/
theorem WeakETHSquare.cslibWeakETH_iff_oaiWeakETH :
    Cslib.Complexity.WeakETH ↔ OAI.Computability.MultitapeWeakETH.WeakETH :=
  ⟨WeakETHSquare.CslibImpOAI.cslib_imp_oai, WeakETHSquare.OAIImpCslib.oai_imp_cslib⟩

/-- **SH is OpenAI's Weak ETH**, via cslib-frontier's `SH_iff_WeakETH`. -/
theorem WeakETHSquare.SH_iff_oaiWeakETH :
    Cslib.Complexity.SH ↔ OAI.Computability.MultitapeWeakETH.WeakETH :=
  Cslib.Complexity.SH_iff_WeakETH.trans WeakETHSquare.cslibWeakETH_iff_oaiWeakETH

/-- **The Weak ETH Square.** The site's textbook Weak ETH, the MIT Hardness Group's
Satisfiability Hypothesis, cslib-frontier's Weak ETH, and OpenAI's multitape Weak ETH are
equivalent. -/
theorem WeakETHSquare.weakETHSquare :
    (OMA.S_weak_exponential_time_hypothesis.SiteWeakETH ↔ Cslib.Complexity.SH) ∧
      (Cslib.Complexity.SH ↔ Cslib.Complexity.WeakETH) ∧
      (Cslib.Complexity.WeakETH ↔ OAI.Computability.MultitapeWeakETH.WeakETH) :=
  ⟨WeakETHSquare.SiteSH.site_iff_SH WeakETHBridge.C2c.siteWeakETH_implies_openAI_WeakETH_unconditional,
    Cslib.Complexity.SH_iff_WeakETH, WeakETHSquare.cslibWeakETH_iff_oaiWeakETH⟩
