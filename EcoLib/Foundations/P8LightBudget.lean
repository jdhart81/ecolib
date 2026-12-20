import Mathlib

/-!
# Land and light in tree-crop mixtures: Lean proofs of the land equivalent ratio and the two-layer Beer-Lambert light budget

`EcoLib.Foundations.P8LightBudget` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `46f9211e5eba`
- `lean/ViridisStatements/P8/LightBudget.lean` (SHA-256 `10b950fa3a1f3791…`)
- `runs/2026-12-19_P8/proofs/P8.LightBudget.lean` (SHA-256 `00bc6e2dd1a77035…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-19_P8/certification.json`
Engine run: 2026-12-19_P8
Public since: 2026-12-19

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P8 · The shared light budget of a tree layer above a crop

Model: two horizontally uniform layers, a tree canopy wholly above a crop canopy. Each layer
intercepts light by the Beer–Lambert law (Monsi and Saeki 1953): a layer with extinction
coefficient `k ≥ 0` and leaf area index `L ≥ 0` transmits the fraction `exp (-(k * L))` of the
light reaching its top. With tree parameters `kt, Lt` and crop parameters `kc, Lc`:

* `tau = exp (-(kt * Lt))`, the fraction transmitted by the trees;
* `sigma = exp (-(kc * Lc))`, the fraction transmitted by the crop;
* `treeI = 1 - tau`, the fraction of incident light intercepted by the trees;
* `cropUnder = tau * (1 - sigma)`, the fraction intercepted by the crop under the trees;
* `cropAlone = 1 - sigma`, the fraction the crop would intercept with no trees;
* `total = treeI + cropUnder`.

`Statement` (each part for all real `kt, Lt, kc, Lc ≥ 0`):
1. budget identity: `total = 1 - exp (-(kt * Lt + kc * Lc))`;
2. bounds: `0 ≤ treeI`, `0 ≤ cropUnder`, `total < 1`, `treeI ≤ total`, `cropAlone ≤ total`;
3. shading: `cropUnder = tau * cropAlone` and `cropUnder ≤ cropAlone`;
4. more tree leaf area: for `Lt ≤ Lt'`, the crop intercepts no more and the two layers together
   intercept no less with `Lt'` than with `Lt`.

This is arithmetic of the exponential function only. No claim is made that any stand is
horizontally uniform, that Beer–Lambert interception holds, or about any value of `k` or `L`.
-/

namespace ViridisStatements.P8.LightBudget

/-- Fraction of incident light transmitted by the tree layer. -/
noncomputable def tau (kt Lt : ℝ) : ℝ := Real.exp (-(kt * Lt))

/-- Fraction of light reaching the crop top that the crop layer transmits. -/
noncomputable def sigma (kc Lc : ℝ) : ℝ := Real.exp (-(kc * Lc))

/-- Fraction of incident light intercepted by the tree layer. -/
noncomputable def treeI (kt Lt : ℝ) : ℝ := 1 - tau kt Lt

/-- Fraction of incident light intercepted by the crop beneath the trees. -/
noncomputable def cropUnder (kt Lt kc Lc : ℝ) : ℝ := tau kt Lt * (1 - sigma kc Lc)

/-- Fraction of incident light the crop would intercept with no trees above it. -/
noncomputable def cropAlone (kc Lc : ℝ) : ℝ := 1 - sigma kc Lc

/-- Fraction of incident light intercepted by the two layers together. -/
noncomputable def total (kt Lt kc Lc : ℝ) : ℝ := treeI kt Lt + cropUnder kt Lt kc Lc

/-- **Proposed sealed target `P8.LightBudget`.** -/
def Statement : Prop :=
  -- 1. budget identity
  (∀ kt Lt kc Lc : ℝ, 0 ≤ kt → 0 ≤ Lt → 0 ≤ kc → 0 ≤ Lc →
      total kt Lt kc Lc = 1 - Real.exp (-(kt * Lt + kc * Lc))) ∧
  -- 2. bounds
  (∀ kt Lt kc Lc : ℝ, 0 ≤ kt → 0 ≤ Lt → 0 ≤ kc → 0 ≤ Lc →
      0 ≤ treeI kt Lt ∧ 0 ≤ cropUnder kt Lt kc Lc ∧ total kt Lt kc Lc < 1 ∧
      treeI kt Lt ≤ total kt Lt kc Lc ∧ cropAlone kc Lc ≤ total kt Lt kc Lc) ∧
  -- 3. shading
  (∀ kt Lt kc Lc : ℝ, 0 ≤ kt → 0 ≤ Lt → 0 ≤ kc → 0 ≤ Lc →
      cropUnder kt Lt kc Lc = tau kt Lt * cropAlone kc Lc ∧
      cropUnder kt Lt kc Lc ≤ cropAlone kc Lc) ∧
  -- 4. more tree leaf area
  (∀ kt Lt kc Lc : ℝ, 0 ≤ kt → 0 ≤ Lt → 0 ≤ kc → 0 ≤ Lc →
      ∀ Lt' : ℝ, Lt ≤ Lt' →
        cropUnder kt Lt' kc Lc ≤ cropUnder kt Lt kc Lc ∧
        total kt Lt kc Lc ≤ total kt Lt' kc Lc)

/-! ## Sanity checks -/

/-- No tree leaf area (`kt * Lt = 0`): the trees transmit everything, intercept nothing, and the
crop under them intercepts what it would alone. -/
example (kc Lc : ℝ) : tau 1 0 = 1 ∧ treeI 1 0 = 0 ∧ cropUnder 1 0 kc Lc = cropAlone kc Lc := by
  simp [tau, treeI, cropUnder, cropAlone]

/-- The same with a positive extinction coefficient `kt = 1/2` and no tree leaves; the total is
then the crop's own interception. -/
example (kc Lc : ℝ) : total (1/2) 0 kc Lc = cropAlone kc Lc := by
  simp [total, treeI, tau, cropUnder, cropAlone]

/-- Witness for part 1 at `kt * Lt = kc * Lc = 0`: nothing is intercepted. -/
example : total 0 0 0 0 = 1 - Real.exp (-(0 * 0 + 0 * 0 : ℝ)) ∧ total 0 0 0 0 = 0 := by
  simp [total, treeI, tau, cropUnder, sigma]

/-- Negative control for part 2: with a negative extinction coefficient `kt = -1` and `Lt = 1`
the "transmission" is `exp 1 > 1`, so `treeI = 1 - exp 1 < 0` and the bound `0 ≤ treeI` fails;
the hypothesis `0 ≤ kt` cannot be dropped. -/
example : treeI (-1) 1 < 0 := by
  have h : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have e : treeI (-1) 1 = 1 - Real.exp 1 := by simp [treeI, tau]
  rw [e]
  linarith

end ViridisStatements.P8.LightBudget


namespace ViridisStatements.P8.LightBudget.Proof

open ViridisStatements.P8.LightBudget

/-- The two-layer transmission is the product of the layer transmissions. -/
lemma tau_mul_sigma (kt Lt kc Lc : ℝ) :
    tau kt Lt * sigma kc Lc = Real.exp (-(kt * Lt + kc * Lc)) := by
  unfold tau sigma
  rw [← Real.exp_add]
  ring_nf

lemma tau_pos (kt Lt : ℝ) : 0 < tau kt Lt := Real.exp_pos _

lemma sigma_pos (kc Lc : ℝ) : 0 < sigma kc Lc := Real.exp_pos _

lemma tau_le_one {kt Lt : ℝ} (hk : 0 ≤ kt) (hL : 0 ≤ Lt) : tau kt Lt ≤ 1 := by
  unfold tau
  rw [Real.exp_le_one_iff]
  have := mul_nonneg hk hL
  linarith

lemma sigma_le_one {kc Lc : ℝ} (hk : 0 ≤ kc) (hL : 0 ≤ Lc) : sigma kc Lc ≤ 1 := by
  unfold sigma
  rw [Real.exp_le_one_iff]
  have := mul_nonneg hk hL
  linarith

/-- Tree transmission does not increase with tree leaf area. -/
lemma tau_anti {kt Lt Lt' : ℝ} (hk : 0 ≤ kt) (h : Lt ≤ Lt') : tau kt Lt' ≤ tau kt Lt := by
  unfold tau
  rw [Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left h hk
  linarith

/-- The budget identity, written through the layer transmissions. -/
lemma total_eq (kt Lt kc Lc : ℝ) :
    total kt Lt kc Lc = 1 - tau kt Lt * sigma kc Lc := by
  unfold total treeI cropUnder
  ring

theorem main : ViridisStatements.P8.LightBudget.Statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. budget identity
    intro kt Lt kc Lc _ _ _ _
    rw [total_eq, tau_mul_sigma]
  · -- 2. bounds
    intro kt Lt kc Lc hkt hLt hkc hLc
    have ht0 := tau_pos kt Lt
    have hs0 := sigma_pos kc Lc
    have ht1 := tau_le_one hkt hLt
    have hs1 := sigma_le_one hkc hLc
    have hp : 0 < tau kt Lt * sigma kc Lc := mul_pos ht0 hs0
    have hcu : 0 ≤ cropUnder kt Lt kc Lc := by
      unfold cropUnder
      exact mul_nonneg ht0.le (by linarith)
    refine ⟨?_, hcu, ?_, ?_, ?_⟩
    · unfold treeI; linarith
    · rw [total_eq]; linarith
    · unfold total; linarith
    · rw [total_eq]
      unfold cropAlone
      have : tau kt Lt * sigma kc Lc ≤ 1 * sigma kc Lc :=
        mul_le_mul_of_nonneg_right ht1 hs0.le
      linarith
  · -- 3. shading
    intro kt Lt kc Lc hkt hLt hkc hLc
    have ht0 := tau_pos kt Lt
    have ht1 := tau_le_one hkt hLt
    have hs1 := sigma_le_one hkc hLc
    refine ⟨rfl, ?_⟩
    unfold cropUnder cropAlone
    have : tau kt Lt * (1 - sigma kc Lc) ≤ 1 * (1 - sigma kc Lc) :=
      mul_le_mul_of_nonneg_right ht1 (by linarith)
    linarith
  · -- 4. more tree leaf area
    intro kt Lt kc Lc hkt _ hkc hLc Lt' h
    have hanti := tau_anti hkt h
    have hs0 := sigma_pos kc Lc
    have hs1 := sigma_le_one hkc hLc
    refine ⟨?_, ?_⟩
    · unfold cropUnder
      exact mul_le_mul_of_nonneg_right hanti (by linarith)
    · rw [total_eq, total_eq]
      have := mul_le_mul_of_nonneg_right hanti hs0.le
      linarith

end ViridisStatements.P8.LightBudget.Proof
