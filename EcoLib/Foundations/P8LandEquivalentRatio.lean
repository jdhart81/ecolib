import Mathlib

/-!
# The land equivalent ratio is the least matching sole-crop area: a Lean proof, with the shared light budget as the next target

`EcoLib.Foundations.P8LandEquivalentRatio` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `a90a2507bbc7`
- `lean/ViridisStatements/P8/LandEquivalentRatio.lean` (SHA-256 `62a6153a54e63ce4…`)
- `runs/2026-12-10_P8/proofs/P8.LandEquivalentRatio.lean` (SHA-256 `18e76c4ab275b8a0…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-10_P8/certification.json`
Engine run: 2026-12-10_P8
Public since: 2026-12-10

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P8 · Land equivalent ratio

Model: a mixture (intercrop or agroforestry system) of components indexed by a finite set `s`.
Component `i` yields `M i > 0` per unit area when grown alone (sole crop) and `Y i ≥ 0` per unit
area of the mixture. The land equivalent ratio (Mead and Willey 1980) is
`ler s M Y = ∑ i ∈ s, Y i / M i`.

An allocation `a i` of sole-crop area to component `i` *matches* one unit area of the mixture when
`Y i ≤ a i * M i` for every `i ∈ s`: the sole crops on that land produce at least what the mixture
produces, component by component.

`Statement` (each part assumes `0 < M i` and `0 ≤ Y i` for all `i ∈ s`):
1. least matching land: every matching allocation uses at least `ler s M Y` units of land, and the
   allocation `a i = Y i / M i` matches with exactly `ler s M Y`;
2. mosaic null: if the mixture is a mosaic of sole crops on area shares `w i` with `∑ w i = 1`
   (no interaction, `Y i = w i * M i`), then `ler s M Y = 1`;
3. land saving: if `1 < ler s M Y`, the land fraction saved `1 - 1 / ler s M Y` lies strictly
   between `0` and `1` and equals `(ler s M Y - 1) / ler s M Y`;
4. ceiling: if no component out-yields its sole crop (`Y i ≤ M i`), then `ler s M Y ≤ s.card`.

This is accounting over real numbers only. No claim is made about any real yield, about yields
being measured under comparable management, or about the value of a mixture: LER compares land
only.
-/

namespace ViridisStatements.P8.LandEquivalentRatio

/-- Land equivalent ratio `∑ i ∈ s, Y i / M i` of mixture yields `Y` against sole-crop yields
`M`, both per unit area. -/
noncomputable def ler {ι : Type} (s : Finset ι) (M Y : ι → ℝ) : ℝ := ∑ i ∈ s, Y i / M i

/-- **Proposed sealed target `P8.LandEquivalentRatio`.** -/
def Statement : Prop :=
  -- 1. least matching land
  (∀ (ι : Type) (s : Finset ι) (M Y : ι → ℝ),
      (∀ i ∈ s, 0 < M i) → (∀ i ∈ s, 0 ≤ Y i) →
      (∀ a : ι → ℝ, (∀ i ∈ s, Y i ≤ a i * M i) → ler s M Y ≤ ∑ i ∈ s, a i) ∧
      ((∀ i ∈ s, Y i ≤ (Y i / M i) * M i) ∧ ∑ i ∈ s, Y i / M i = ler s M Y)) ∧
  -- 2. mosaic null
  (∀ (ι : Type) (s : Finset ι) (M Y : ι → ℝ),
      (∀ i ∈ s, 0 < M i) → (∀ i ∈ s, 0 ≤ Y i) →
      ∀ w : ι → ℝ, ∑ i ∈ s, w i = 1 → (∀ i ∈ s, Y i = w i * M i) → ler s M Y = 1) ∧
  -- 3. land saving
  (∀ (ι : Type) (s : Finset ι) (M Y : ι → ℝ),
      (∀ i ∈ s, 0 < M i) → (∀ i ∈ s, 0 ≤ Y i) →
      1 < ler s M Y →
        0 < 1 - 1 / ler s M Y ∧ 1 - 1 / ler s M Y < 1 ∧
        1 - 1 / ler s M Y = (ler s M Y - 1) / ler s M Y) ∧
  -- 4. ceiling
  (∀ (ι : Type) (s : Finset ι) (M Y : ι → ℝ),
      (∀ i ∈ s, 0 < M i) → (∀ i ∈ s, 0 ≤ Y i) →
      (∀ i ∈ s, Y i ≤ M i) → ler s M Y ≤ s.card)

/-! ## Sanity checks -/

/-- Witness: sole yields `M = (4, 2)`, mixture yields `Y = (3, 1)` give
`LER = 3/4 + 1/2 = 5/4` and a land saving `1 - 1/(5/4) = 1/5`. -/
example : ler Finset.univ ![(4 : ℝ), 2] ![(3 : ℝ), 1] = 5/4 ∧
    1 - 1 / ler Finset.univ ![(4 : ℝ), 2] ![(3 : ℝ), 1] = 1/5 := by
  norm_num [ler, Fin.sum_univ_two]

/-- The same witness: the allocation `a = Y / M = (3/4, 1/2)` matches the mixture with
equality in each component, and `(LER - 1)/LER = 1/5` as well. -/
example : (3 : ℝ) ≤ (3/4) * 4 ∧ (1 : ℝ) ≤ (1/2) * 2 ∧
    (ler Finset.univ ![(4 : ℝ), 2] ![(3 : ℝ), 1] - 1) /
      ler Finset.univ ![(4 : ℝ), 2] ![(3 : ℝ), 1] = 1/5 := by
  norm_num [ler, Fin.sum_univ_two]

/-- A smaller allocation fails to match: `a = (1/2, 1/2)` uses `1 < 5/4` units of land, and
indeed `3 > (1/2) * 4`. -/
example : ¬ ((3 : ℝ) ≤ (1/2) * 4) := by norm_num

/-- Mosaic null: half the land in each sole crop (`w = (1/2, 1/2)`, `Y = w * M = (2, 1)`) gives
`LER = 1`. -/
example : ler Finset.univ ![(4 : ℝ), 2] ![(2 : ℝ), 1] = 1 := by
  norm_num [ler, Fin.sum_univ_two]

/-- Negative control for part 2: with `Y = M` on two components the "shares" are `w = (1, 1)`,
which sum to `2`, not `1`, and the LER is `2`; the hypothesis `∑ w i = 1` cannot be dropped. -/
example : ler Finset.univ ![(4 : ℝ), 2] ![(4 : ℝ), 2] = 2 ∧
    ∑ i : Fin 2, ![(1 : ℝ), 1] i = 2 := by
  norm_num [ler, Fin.sum_univ_two]

/-- The ceiling of part 4 is attained: `Y = M` on two components gives `LER = 2 = card`. -/
example : ler Finset.univ ![(4 : ℝ), 2] ![(4 : ℝ), 2] = (Finset.univ : Finset (Fin 2)).card := by
  norm_num [ler, Fin.sum_univ_two]

/-- Negative control for part 4: if a component out-yields its sole crop (`Y = (8, 2)` against
`M = (4, 2)`), the LER is `3 > 2`. -/
example : (2 : ℝ) < ler Finset.univ ![(4 : ℝ), 2] ![(8 : ℝ), 2] := by
  norm_num [ler, Fin.sum_univ_two]

/-! `decide` cannot evaluate real (or, under this toolchain, rational) arithmetic, so the checks
above use `norm_num`. The arithmetic of the witness and of the mosaic control is mirrored here in
natural numbers by cross-multiplication and checked by `decide`. -/

/-- `3/4 + 1/2 = 5/4`, cross-multiplied: `(3·2 + 1·4)·4 = 5·(4·2)`; and the saving
`1 - 4/5 = 1/5`: `5 - 4 = 1`. -/
example : (3 * 2 + 1 * 4) * 4 = 5 * (4 * 2) ∧ 5 - 4 = 1 := by decide

/-- Mosaic control: shares `(1, 1)` sum to `2 ≠ 1`, while shares `(1, 1)/2` sum to `1`. -/
example : 1 + 1 ≠ 1 ∧ 1 + 1 = 2 * 1 := by decide

end ViridisStatements.P8.LandEquivalentRatio


namespace ViridisStatements.P8.LandEquivalentRatio.Proof

open ViridisStatements.P8.LandEquivalentRatio

/-- Part 1: any matching allocation uses at least `ler` units of land. -/
theorem least_matching {ι : Type} (s : Finset ι) (M Y : ι → ℝ)
    (hM : ∀ i ∈ s, 0 < M i) (a : ι → ℝ) (ha : ∀ i ∈ s, Y i ≤ a i * M i) :
    ler s M Y ≤ ∑ i ∈ s, a i := by
  unfold ler
  refine Finset.sum_le_sum fun i hi => ?_
  rw [div_le_iff₀ (hM i hi)]
  exact ha i hi

/-- Part 1: the allocation `Y i / M i` matches with equality. -/
theorem canonical_matches {ι : Type} (s : Finset ι) (M Y : ι → ℝ)
    (hM : ∀ i ∈ s, 0 < M i) : ∀ i ∈ s, Y i ≤ (Y i / M i) * M i := by
  intro i hi
  rw [div_mul_cancel₀ _ (hM i hi).ne']

/-- Part 2: a non-interacting mosaic has `ler = 1`. -/
theorem mosaic_null {ι : Type} (s : Finset ι) (M Y : ι → ℝ)
    (hM : ∀ i ∈ s, 0 < M i) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (hY : ∀ i ∈ s, Y i = w i * M i) : ler s M Y = 1 := by
  unfold ler
  rw [← hw]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hY i hi, mul_div_cancel_right₀ _ (hM i hi).ne']

/-- Part 3: land saving `1 - 1/L` for `L > 1`. -/
theorem land_saving (L : ℝ) (hL : 1 < L) :
    0 < 1 - 1 / L ∧ 1 - 1 / L < 1 ∧ 1 - 1 / L = (L - 1) / L := by
  have hL0 : 0 < L := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : 1 / L < 1 := by rw [div_lt_one hL0]; exact hL
    linarith
  · have : 0 < 1 / L := by positivity
    linarith
  · field_simp

/-- Part 4: without overyielding, `ler ≤ card`. -/
theorem ceiling {ι : Type} (s : Finset ι) (M Y : ι → ℝ)
    (hM : ∀ i ∈ s, 0 < M i) (hYM : ∀ i ∈ s, Y i ≤ M i) : ler s M Y ≤ s.card := by
  unfold ler
  have h : ∑ i ∈ s, Y i / M i ≤ ∑ _i ∈ s, (1 : ℝ) :=
    Finset.sum_le_sum fun i hi => (div_le_one (hM i hi)).mpr (hYM i hi)
  simpa using h

theorem main : ViridisStatements.P8.LandEquivalentRatio.Statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι s M Y hM _hY
    exact ⟨fun a ha => least_matching s M Y hM a ha, canonical_matches s M Y hM, rfl⟩
  · intro ι s M Y hM _hY w hw hYw
    exact mosaic_null s M Y hM w hw hYw
  · intro ι s M Y _hM _hY hL
    exact land_saving _ hL
  · intro ι s M Y hM _hY hYM
    exact ceiling s M Y hM hYM

end ViridisStatements.P8.LandEquivalentRatio.Proof
