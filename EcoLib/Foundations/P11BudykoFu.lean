import Mathlib

/-!
# A Formal Core for Catchment Water: A Lean Proof of the Supply and Energy Limits of Fu's Budyko Curve

`EcoLib.Foundations.P11BudykoFu` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `e3832868f2a5`
- `lean/ViridisStatements/P11/BudykoFu.lean` (SHA-256 `3713c5ac3642ea71…`)
- `runs/2026-12-20_P11/proofs/P11.BudykoFu.lean` (SHA-256 `f616a1d2ca3389f8…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-20_P11/certification.json`
Engine run: 2026-12-20_P11
Public since: 2026-12-20

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P11 · Fu's form of the Budyko curve and its supply and energy limits

Model: over the long term a catchment's mean annual evaporation `E` is set by its mean annual
precipitation `P` (the water supply) and its potential evaporation `E₀` (the energy supply).
Budyko's framework writes the evaporative fraction `E / P` as a function of the aridity index
`φ = E₀ / P`. Fu's form (Fu 1981; Zhang et al. 2004) is

  `fu φ w = 1 + φ - (1 + φ ^ w) ^ (1 / w)`,   `φ ≥ 0`, `w ≥ 1`,

with `^` the real power `Real.rpow` and `w` a catchment parameter. The two limits of the Budyko
framework are the supply limit `E / P ≤ 1` (a catchment cannot evaporate more than it receives,
over the long term) and the energy limit `E / P ≤ φ`, that is `E ≤ E₀`.

`Statement` (each part for all real `φ, w` with `0 ≤ φ` and `1 ≤ w`):
1. non-negative: `0 ≤ fu φ w`;
2. energy limit: `fu φ w ≤ φ`;
3. supply limit: `fu φ w ≤ 1`;
4. no evaporation at `w = 1`: `fu φ 1 = 0`.

This is real analysis of one formula. Fu's curve is an assumed empirical form; `φ` and `w` are
catchment inputs. No claim is made that any catchment follows the curve, about any value of `φ`
or `w`, or about how land cover (forest or otherwise) changes `w`.
-/

namespace ViridisStatements.P11.BudykoFu

/-- Fu's evaporative fraction `E / P` at aridity index `φ` and parameter `w`. -/
noncomputable def fu (φ w : ℝ) : ℝ := 1 + φ - (1 + φ ^ w) ^ (1 / w)

/-- **Proposed sealed target `P11.BudykoFu`.** -/
def Statement : Prop :=
  -- 1. non-negative
  (∀ φ w : ℝ, 0 ≤ φ → 1 ≤ w → 0 ≤ fu φ w) ∧
  -- 2. energy limit
  (∀ φ w : ℝ, 0 ≤ φ → 1 ≤ w → fu φ w ≤ φ) ∧
  -- 3. supply limit
  (∀ φ w : ℝ, 0 ≤ φ → 1 ≤ w → fu φ w ≤ 1) ∧
  -- 4. no evaporation at `w = 1`
  (∀ φ : ℝ, 0 ≤ φ → fu φ 1 = 0)

/-! ## Sanity checks -/

/-- Witness. `φ = 1`, `w = 2`: `fu = 2 - √2`. -/
example : fu 1 2 = 2 - Real.sqrt 2 := by
  rw [fu, Real.sqrt_eq_rpow, Real.one_rpow]
  norm_num

/-- The witness `2 - √2` lies in `[0, 1]`, as parts 1 and 3 require (and below `φ = 1`). -/
example : 0 ≤ 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 ≤ 1 := by
  have h1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  constructor <;> linarith

/-- The same witness, squared out and checked by `decide` over the integers: `s = 2 - √2` is the root
of `s ^ 2 - 4 s + 2 = 0` in `[0, 1]`, and that polynomial changes sign on `[0, 1]`
(`+2` at `0`, `-1` at `1`; integer arithmetic). -/
example : ((0 : ℤ) ^ 2 - 4 * 0 + 2 = 2) ∧ ((1 : ℤ) ^ 2 - 4 * 1 + 2 = -1) := by
  decide

/-- Witness. No energy (`φ = 0`): `fu 0 w = 0` for every `w ≥ 1`. -/
example (w : ℝ) (hw : 1 ≤ w) : fu 0 w = 0 := by
  have hw0 : w ≠ 0 := by positivity
  simp [fu, Real.zero_rpow hw0]

/-- Witness for part 4 at `φ = 3`: `fu 3 1 = 0`. -/
example : fu 3 1 = 0 := by
  norm_num [fu]

/-- Negative control for part 1. Below the range, at `w = 1/2` and `φ = 1`:
`fu 1 (1/2) = 2 - 2 ^ 2 = -2 < 0`, so the hypothesis `1 ≤ w` cannot be dropped. -/
example : fu 1 (1 / 2) = -2 := by
  rw [fu, Real.one_rpow]
  norm_num

/-- The arithmetic of the negative control, checked by `decide` over the integers. -/
example : (1 : ℤ) + 1 - (1 + 1) ^ 2 = -2 ∧ (1 : ℤ) + 1 - (1 + 1) ^ 2 < 0 := by
  decide

end ViridisStatements.P11.BudykoFu


namespace ViridisStatements.P11.BudykoFu.Proof

open ViridisStatements.P11.BudykoFu

/-- `(x ^ w) ^ (1 / w) = x` for `x ≥ 0` and `w ≥ 1`. -/
lemma rpow_rpow_inv' {x w : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) : (x ^ w) ^ (1 / w) = x := by
  have hw0 : w ≠ 0 := by positivity
  rw [← Real.rpow_mul hx, mul_one_div_cancel hw0, Real.rpow_one]

/-- Lower bound by the water supply: `1 ≤ (1 + φ ^ w) ^ (1 / w)`. -/
lemma one_le_root {φ w : ℝ} (hφ : 0 ≤ φ) (hw : 1 ≤ w) : 1 ≤ (1 + φ ^ w) ^ (1 / w) := by
  have h1 : 1 ≤ 1 + φ ^ w := by have := Real.rpow_nonneg hφ w; linarith
  exact Real.one_le_rpow h1 (by positivity)

/-- Lower bound by the energy supply: `φ ≤ (1 + φ ^ w) ^ (1 / w)`. -/
lemma phi_le_root {φ w : ℝ} (hφ : 0 ≤ φ) (hw : 1 ≤ w) : φ ≤ (1 + φ ^ w) ^ (1 / w) := by
  have hle : φ ^ w ≤ 1 + φ ^ w := by linarith
  calc φ = (φ ^ w) ^ (1 / w) := (rpow_rpow_inv' hφ hw).symm
    _ ≤ (1 + φ ^ w) ^ (1 / w) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hφ w) hle (by positivity)

/-- Superadditivity of `x ↦ x ^ w` at `1` and `φ`: `1 + φ ^ w ≤ (1 + φ) ^ w`. -/
lemma one_add_rpow_le {φ w : ℝ} (hφ : 0 ≤ φ) (hw : 1 ≤ w) : 1 + φ ^ w ≤ (1 + φ) ^ w := by
  have hpos : 0 < 1 + φ := by linarith
  have hw1 : 0 ≤ w - 1 := by linarith
  have hsplit : ∀ x : ℝ, 0 < x → x ^ w = x ^ (w - 1) * x := by
    intro x hx
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  have hA : 1 ≤ (1 + φ) ^ (w - 1) := Real.one_le_rpow (by linarith) hw1
  have hB : φ ^ (w - 1) ≤ (1 + φ) ^ (w - 1) := Real.rpow_le_rpow hφ (by linarith) hw1
  have hφw : φ ^ w ≤ (1 + φ) ^ (w - 1) * φ := by
    rcases hφ.lt_or_eq with h | h
    · rw [hsplit φ h]
      exact mul_le_mul_of_nonneg_right hB hφ
    · subst h
      rw [Real.zero_rpow (by positivity)]
      simp
  rw [hsplit _ hpos]
  nlinarith

/-- Upper bound: `(1 + φ ^ w) ^ (1 / w) ≤ 1 + φ`. -/
lemma root_le {φ w : ℝ} (hφ : 0 ≤ φ) (hw : 1 ≤ w) : (1 + φ ^ w) ^ (1 / w) ≤ 1 + φ := by
  have h0 : 0 ≤ 1 + φ ^ w := by have := Real.rpow_nonneg hφ w; linarith
  calc (1 + φ ^ w) ^ (1 / w) ≤ ((1 + φ) ^ w) ^ (1 / w) :=
        Real.rpow_le_rpow h0 (one_add_rpow_le hφ hw) (by positivity)
    _ = 1 + φ := rpow_rpow_inv' (by linarith) hw

theorem main : ViridisStatements.P11.BudykoFu.Statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ w hφ hw
    have := root_le hφ hw
    unfold fu; linarith
  · intro φ w hφ hw
    have := one_le_root hφ hw
    unfold fu; linarith
  · intro φ w hφ hw
    have := phi_le_root hφ hw
    unfold fu; linarith
  · intro φ _
    simp [fu]

end ViridisStatements.P11.BudykoFu.Proof
