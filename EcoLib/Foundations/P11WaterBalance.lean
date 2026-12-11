import Mathlib

/-!
# A Lean proof of the telescoping catchment water balance and its runoff bound

`EcoLib.Foundations.P11WaterBalance` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `e91f4c32a872`
- `lean/ViridisStatements/P11/WaterBalance.lean` (SHA-256 `ae3985eef6d9f020…`)
- `runs/2026-12-11_P11/proofs/P11.WaterBalance.lean` (SHA-256 `6ee1497366be4e4e…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-11_P11/certification.json`
Engine run: 2026-12-11_P11
Public since: 2026-12-11

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P11 · The catchment water balance

Model: a catchment observed over discrete periods `i = 0, 1, 2, …`. In period `i` it receives
precipitation `P i`, loses evaporation `E i` and runoff `Q i`, and its storage (soil water,
groundwater, snow, lakes) at the start of period `i` is `S i`. The storage recursion

  `S (i + 1) = S i + P i - E i - Q i`

is the conservation of water in the catchment, assuming no other inflow or outflow (no
inter-basin transfer, no deep leakage past the gauge, no abstraction). All quantities are real
numbers in the same unit (for example mm over the catchment area).

`Statement` (for all `P E Q S : ℕ → ℝ` obeying the recursion, and every `n : ℕ`):
1. telescoping: `S n - S 0 = ∑ i ∈ range n, (P i - E i - Q i)`;
2. closure: if `S n = S 0`, then `∑ Q = ∑ P - ∑ E` over `range n`;
3. runoff bound: if `S 0 ≤ S n` and `0 ≤ E i` for every `i < n`, then `∑ Q ≤ ∑ P`;
4. runoff ratio: under the hypotheses of part 3 and `0 < ∑ P`, `(∑ Q) / (∑ P) ≤ 1`.

This is an accounting identity and its consequences. It estimates no term of the balance and
makes no claim about any measured precipitation, evaporation, runoff or storage. The runoff bound
needs storage not to fall over the period: a catchment that drains its storage can yield more
runoff than it received as precipitation.
-/

namespace ViridisStatements.P11.WaterBalance

/-- The storage recursion: storage changes by precipitation minus evaporation minus runoff. -/
def Balance (P E Q S : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, S (i + 1) = S i + P i - E i - Q i

/-- **Proposed sealed target `P11.WaterBalance`.** -/
def Statement : Prop :=
  ∀ (P E Q S : ℕ → ℝ), Balance P E Q S → ∀ n : ℕ,
    -- 1. telescoping
    (S n - S 0 = ∑ i ∈ Finset.range n, (P i - E i - Q i)) ∧
    -- 2. closure
    (S n = S 0 →
      ∑ i ∈ Finset.range n, Q i =
        ∑ i ∈ Finset.range n, P i - ∑ i ∈ Finset.range n, E i) ∧
    -- 3. runoff bound
    (S 0 ≤ S n → (∀ i < n, 0 ≤ E i) →
      ∑ i ∈ Finset.range n, Q i ≤ ∑ i ∈ Finset.range n, P i) ∧
    -- 4. runoff ratio
    (S 0 ≤ S n → (∀ i < n, 0 ≤ E i) → 0 < ∑ i ∈ Finset.range n, P i →
      (∑ i ∈ Finset.range n, Q i) / (∑ i ∈ Finset.range n, P i) ≤ 1)

/-! ## Sanity checks -/

/-- Witness. Three periods with `P = 10, 8, 6`, `E = 4, 4, 4`, `Q = 5, 4, 3` from `S 0 = 20`
(integer data, checked by `decide`): storage goes `20 → 21 → 21 → 20`, so it is unchanged, and
total runoff `12` equals total precipitation `24` minus total evaporation `12` (part 2). -/
example :
    let P : List ℤ := [10, 8, 6]
    let E : List ℤ := [4, 4, 4]
    let Q : List ℤ := [5, 4, 3]
    let S : List ℤ := [20, 21, 21, 20]
    (∀ i : Fin 3, S[i.val]! + P[i.val]! - E[i.val]! - Q[i.val]! = S[i.val + 1]!) ∧
      S[3]! = S[0]! ∧ Q.sum = 12 ∧ P.sum = 24 ∧ E.sum = 12 ∧ Q.sum = P.sum - E.sum := by
  decide

/-- The same witness over the reals, as an instance of `Balance`: the data extended by zero
fluxes after period 2 (storage then stays at 20) obey the recursion for every period. -/
example :
    Balance (fun i => ([10, 8, 6] : List ℝ).getD i 0) (fun i => ([4, 4, 4] : List ℝ).getD i 0)
      (fun i => ([5, 4, 3] : List ℝ).getD i 0) (fun i => ([20, 21, 21] : List ℝ).getD i 20) := by
  intro i
  match i with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | k + 3 => simp

/-- Witness over the reals: the three-period sums of the example above. -/
example :
    ∑ i ∈ Finset.range 3, ([5, 4, 3] : List ℝ).getD i 0 =
      ∑ i ∈ Finset.range 3, ([10, 8, 6] : List ℝ).getD i 0 -
        ∑ i ∈ Finset.range 3, ([4, 4, 4] : List ℝ).getD i 0 := by
  simp [Finset.sum_range_succ]
  norm_num

/-- Negative control for part 3. Storage falls: `S 0 = 10`, `P 0 = 5`, `E 0 = 0`, `Q 0 = 8`
gives `S 1 = 7 < S 0`, and the one-period runoff `8` exceeds the precipitation `5`. The
hypothesis `S 0 ≤ S n` cannot be dropped. -/
example :
    (10 : ℤ) + 5 - 0 - 8 = 7 ∧ (7 : ℤ) < 10 ∧ (5 : ℤ) < 8 := by
  decide

end ViridisStatements.P11.WaterBalance


namespace ViridisStatements.P11.WaterBalance.Proof

open ViridisStatements.P11.WaterBalance

/-- Telescoping: the storage change over `n` periods is the sum of the net fluxes. -/
theorem telescope (P E Q S : ℕ → ℝ) (h : Balance P E Q S) (n : ℕ) :
    S n - S 0 = ∑ i ∈ Finset.range n, (P i - E i - Q i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, h k]
    ring

/-- The telescoped balance split into the three flux sums. -/
theorem split (P E Q S : ℕ → ℝ) (h : Balance P E Q S) (n : ℕ) :
    S n - S 0 = ∑ i ∈ Finset.range n, P i - ∑ i ∈ Finset.range n, E i
      - ∑ i ∈ Finset.range n, Q i := by
  rw [telescope P E Q S h n, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- Runoff bound: with storage not falling and evaporation nonnegative, `∑ Q ≤ ∑ P`. -/
theorem runoff_le (P E Q S : ℕ → ℝ) (h : Balance P E Q S) (n : ℕ)
    (hS : S 0 ≤ S n) (hE : ∀ i < n, 0 ≤ E i) :
    ∑ i ∈ Finset.range n, Q i ≤ ∑ i ∈ Finset.range n, P i := by
  have hs := split P E Q S h n
  have hEsum : 0 ≤ ∑ i ∈ Finset.range n, E i :=
    Finset.sum_nonneg fun i hi => hE i (Finset.mem_range.mp hi)
  linarith

theorem main : ViridisStatements.P11.WaterBalance.Statement := by
  intro P E Q S h n
  refine ⟨telescope P E Q S h n, ?_, runoff_le P E Q S h n, ?_⟩
  · intro hS
    have hs := split P E Q S h n
    linarith
  · intro hS hE hP
    rw [div_le_one hP]
    exact runoff_le P E Q S h n hS hE

end ViridisStatements.P11.WaterBalance.Proof
