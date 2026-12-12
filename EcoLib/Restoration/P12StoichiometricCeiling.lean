import Mathlib

/-!
# The Stoichiometric Ceiling on Forest Carbon Gain: A Lean Proof for a Carbon-Nitrogen Accounting Kernel

`EcoLib.Restoration.P12StoichiometricCeiling` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `f750199fdff0`
- `lean/ViridisStatements/P12/StoichiometricCeiling.lean` (SHA-256 `9568fea86f0864df…`)
- `runs/2026-12-12_P12/proofs/P12.StoichiometricCeiling.lean` (SHA-256 `f1c20b7fbeb6e8bf…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-12_P12/certification.json`
Engine run: 2026-12-12_P12
Public since: 2026-12-12

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P12 · Stoichiometric ceiling on carbon gain

Model: new biomass is built at a fixed carbon-to-nitrogen ratio `r > 0`. With available nitrogen
`N ≥ 0` and a carbon potential `Cpot ≥ 0` (the carbon gain that the other limits, such as light,
water and the growing season, would allow), the carbon gain is the sharp minimum
`gain r N Cpot = min Cpot (r * N)` (Liebig's law of the minimum with two limits).

`Statement`: for all real `r`, `N`, `Cpot`, `d` with `0 < r`, `0 ≤ N`, `0 ≤ Cpot`, `0 ≤ d`,
1. ceiling: `gain r N Cpot ≤ r * N` and `gain r N Cpot ≤ Cpot`;
2. marginal bound: adding nitrogen `d` raises the gain by at least `0` and at most `r * d`;
3. nitrogen-limited: if `r * (N + d) ≤ Cpot`, adding `d` raises the gain by exactly `r * d`;
4. saturated: if `Cpot ≤ r * N`, adding `d` leaves the gain unchanged.

This is arithmetic about the definition below. A fixed C:N ratio and a sharp minimum are model
assumptions; `r`, `N` and `Cpot` are field inputs, and no ratio, nitrogen stock, carbon potential,
delivery or carbon outcome is certified.
-/

namespace ViridisStatements.P12.StoichiometricCeiling

/-- Carbon gain from nitrogen `N` built at C:N ratio `r`, capped by the carbon potential `Cpot`. -/
def gain (r N Cpot : ℝ) : ℝ := min Cpot (r * N)

/-- **Proposed sealed target `P12.StoichiometricCeiling`.** -/
def Statement : Prop :=
  -- (1) ceiling
  (∀ r N Cpot : ℝ, 0 < r → 0 ≤ N → 0 ≤ Cpot →
      gain r N Cpot ≤ r * N ∧ gain r N Cpot ≤ Cpot) ∧
  -- (2) marginal bound
  (∀ r N Cpot d : ℝ, 0 < r → 0 ≤ N → 0 ≤ Cpot → 0 ≤ d →
      0 ≤ gain r (N + d) Cpot - gain r N Cpot ∧
      gain r (N + d) Cpot - gain r N Cpot ≤ r * d) ∧
  -- (3) nitrogen-limited: every unit of added nitrogen carries `r` units of carbon
  (∀ r N Cpot d : ℝ, 0 < r → 0 ≤ N → 0 ≤ Cpot → 0 ≤ d →
      r * (N + d) ≤ Cpot → gain r (N + d) Cpot - gain r N Cpot = r * d) ∧
  -- (4) saturated: once the carbon potential binds, added nitrogen gives nothing
  (∀ r N Cpot d : ℝ, 0 < r → 0 ≤ N → 0 ≤ Cpot → 0 ≤ d →
      Cpot ≤ r * N → gain r (N + d) Cpot = gain r N Cpot)

/-! ## Sanity checks -/

/-- Witness: `r = 30`, `N = 2`, `Cpot = 100` gives a gain of `60` (nitrogen-limited). -/
example : gain 30 2 100 = 60 := by
  norm_num [gain]

/-- Adding `d = 1` gives `90`, exactly `r * d = 30` more (part 3 applies: `30 * 3 ≤ 100`). -/
example : gain 30 (2 + 1) 100 = 90 ∧ gain 30 (2 + 1) 100 - gain 30 2 100 = 30 * 1 := by
  norm_num [gain]

/-- Adding `d = 3` gives `100`: capped, a rise of `40 < r * d = 90`. -/
example : gain 30 (2 + 3) 100 = 100 ∧
    gain 30 (2 + 3) 100 - gain 30 2 100 = 40 ∧ (40 : ℝ) < 30 * 3 := by
  norm_num [gain]

/-- Saturated (part 4): with `N = 4` the cap `100 ≤ 120` binds, and adding `d = 1` gives nothing. -/
example : gain 30 (4 + 1) 100 = gain 30 4 100 := by
  norm_num [gain]

/-- Negative control for the hypothesis `0 ≤ d` in part 2: removing nitrogen (`d = -1`) lowers
the gain from `60` to `30`, so the lower bound `0 ≤ gain r (N + d) Cpot - gain r N Cpot` fails. -/
example : gain 30 (2 + (-1)) 100 - gain 30 2 100 < 0 := by
  norm_num [gain]

end ViridisStatements.P12.StoichiometricCeiling


namespace ViridisStatements.P12.StoichiometricCeiling.Proof

open ViridisStatements.P12.StoichiometricCeiling

/-- The gain is capped by both limits. -/
lemma gain_le (r N Cpot : ℝ) : gain r N Cpot ≤ r * N ∧ gain r N Cpot ≤ Cpot :=
  ⟨min_le_right _ _, min_le_left _ _⟩

/-- Adding `d ≥ 0` of nitrogen raises the gain by between `0` and `r * d`. -/
lemma gain_marginal (r N Cpot d : ℝ) (hr : 0 < r) (hd : 0 ≤ d) :
    0 ≤ gain r (N + d) Cpot - gain r N Cpot ∧
      gain r (N + d) Cpot - gain r N Cpot ≤ r * d := by
  have hrd : 0 ≤ r * d := mul_nonneg hr.le hd
  unfold gain
  constructor
  · have : min Cpot (r * N) ≤ min Cpot (r * (N + d)) :=
      min_le_min le_rfl (by nlinarith)
    linarith
  · rcases le_total Cpot (r * N) with h | h
    · rw [min_eq_left h, min_eq_left (by nlinarith)]; linarith
    · rw [min_eq_right h]
      have := min_le_right Cpot (r * (N + d))
      nlinarith

theorem main : Statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r N Cpot _ _ _
    exact gain_le r N Cpot
  · intro r N Cpot d hr _ _ hd
    exact gain_marginal r N Cpot d hr hd
  · intro r N Cpot d hr _ _ hd h
    have hrd : 0 ≤ r * d := mul_nonneg hr.le hd
    unfold gain
    rw [min_eq_right h, min_eq_right (by nlinarith)]
    ring
  · intro r N Cpot d hr _ _ hd h
    have hrd : 0 ≤ r * d := mul_nonneg hr.le hd
    unfold gain
    rw [min_eq_left h, min_eq_left (by nlinarith)]

end ViridisStatements.P12.StoichiometricCeiling.Proof
