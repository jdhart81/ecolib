import Mathlib

/-!
# Persistence thresholds under habitat loss: Lean proofs of the Levins extinction threshold and of power-law species-area bounds

`EcoLib.Foundations.P7SpeciesArea` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `634d45b29e6f`
- `lean/ViridisStatements/P7/SpeciesArea.lean` (SHA-256 `44799264a48c075d…`)
- `runs/2026-12-16_P7/proofs/P7.SpeciesArea.lean` (SHA-256 `c5f5665007025b5c…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-16_P7/certification.json`
Engine run: 2026-12-16_P7
Public since: 2026-12-16

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P7 · Bounds from a power-law species–area relationship

Model (Arrhenius 1921): species number follows `S = k·A^z` with `0 < z ≤ 1`. If a fraction `a` of
the area `A` is kept, the fraction of species kept is `S(a·A)/S(A) = a^z`; the constant `k` (and
`A`) cancels. To keep a fraction `s` of the species the area fraction needed is `s^(1/z)`.
Powers are real powers (`Real.rpow`).

The power law is an empirical regularity that this module **assumes** only through the
interpretation above; the mathematics below is about `a ^ z` for real `a, z`. Nothing is claimed
about extinction debt, about which species are lost, about where the remaining habitat lies, or
about any value of `z`.

`Statement`, each part for all real `z` with `0 < z ≤ 1`:
1. retained fraction bound: `a ≤ a^z ≤ 1` for `0 ≤ a ≤ 1`;
2. strict gain: if `z < 1`, then `a < a^z` for `0 < a < 1`;
3. monotone: `a^z ≤ b^z` for `0 ≤ a ≤ b`;
4. area needed: for `0 ≤ s ≤ 1`, `(s^(1/z))^z = s` and `s^(1/z) ≤ s`.
-/

namespace ViridisStatements.P7.SpeciesArea

/-- **Proposed sealed target `P7.SpeciesArea`.** Here `a ^ z` is the fraction of species kept
when a fraction `a` of the area is kept, and `s ^ (1 / z)` the area fraction needed to keep a
fraction `s` of the species. -/
def Statement : Prop :=
  (∀ z : ℝ, 0 < z → z ≤ 1 →
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a ≤ a ^ z ∧ a ^ z ≤ 1) ∧
  (∀ z : ℝ, 0 < z → z ≤ 1 → z < 1 →
      ∀ a : ℝ, 0 < a → a < 1 → a < a ^ z) ∧
  (∀ z : ℝ, 0 < z → z ≤ 1 →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ z ≤ b ^ z) ∧
  (∀ z : ℝ, 0 < z → z ≤ 1 →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (s ^ (1 / z)) ^ z = s ∧ s ^ (1 / z) ≤ s)

/-! ## Sanity checks -/

/-- Witness: `z = 1/2`, `a = 1/4` gives `a^z = 1/2`: keeping a quarter of the area keeps half
the species. -/
example : (1/4 : ℝ) ^ (1/2 : ℝ) = 1/2 := by
  have h : (1/4 : ℝ) = (1/2) ^ (2 : ℝ) := by norm_num
  rw [h, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Witness: `z = 1/2`, `s = 1/2` gives area fraction `s^(1/z) = s^2 = 1/4`. -/
example : (1/2 : ℝ) ^ ((1 : ℝ) / (1/2)) = 1/4 := by
  rw [show (1 : ℝ) / (1/2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Negative control for part 1: the bound fails for `z = 2 > 1`, since `(1/2)^2 = 1/4 < 1/2`. -/
example : (1/2 : ℝ) ^ (2 : ℝ) < 1/2 := by
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

end ViridisStatements.P7.SpeciesArea


namespace ViridisStatements.P7.SpeciesArea.Proof

/-- Part 1: for `0 ≤ a ≤ 1` and `0 < z ≤ 1`, `a ≤ a ^ z ≤ 1`. -/
lemma retained_bounds {z a : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a ≤ a ^ z ∧ a ^ z ≤ 1 := by
  refine ⟨?_, Real.rpow_le_one ha ha1 hz.le⟩
  calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    _ ≤ a ^ z := Real.rpow_le_rpow_of_exponent_ge' ha ha1 hz.le hz1

/-- Part 2: for `0 < z < 1` and `0 < a < 1`, `a < a ^ z`. -/
lemma strict_gain {z a : ℝ} (hz1 : z < 1) (ha : 0 < a) (ha1 : a < 1) : a < a ^ z := by
  calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    _ < a ^ z := Real.rpow_lt_rpow_of_exponent_gt ha ha1 hz1

/-- Part 3: `a ↦ a ^ z` is monotone on `[0, ∞)` for `0 < z`. -/
lemma monotone_rpow {z a b : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ z ≤ b ^ z :=
  Real.rpow_le_rpow ha hab hz.le

/-- Part 4: the area fraction `s ^ (1 / z)` keeps exactly `s` and is at most `s`. -/
lemma area_needed {z s : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (s ^ (1 / z)) ^ z = s ∧ s ^ (1 / z) ≤ s := by
  have hinv : (1 : ℝ) ≤ 1 / z := by
    rw [le_div_iff₀ hz]; linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_mul hs, one_div_mul_cancel hz.ne', Real.rpow_one]
  · calc s ^ (1 / z) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hs hs1 zero_le_one hinv
      _ = s := Real.rpow_one s

theorem main : ViridisStatements.P7.SpeciesArea.Statement :=
  ⟨fun _ hz hz1 _ ha ha1 => retained_bounds hz hz1 ha ha1,
   fun _ _ _ hz1 _ ha ha1 => strict_gain hz1 ha ha1,
   fun _ hz _ _ _ ha hab => monotone_rpow hz ha hab,
   fun _ hz hz1 _ hs hs1 => area_needed hz hz1 hs hs1⟩

end ViridisStatements.P7.SpeciesArea.Proof
