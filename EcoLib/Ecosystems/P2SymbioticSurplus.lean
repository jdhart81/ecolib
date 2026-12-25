import Mathlib

/-!
# Re-certifying the Live Viridis OS Decision Kernels: A Lean Proof of the Symbiotic Surplus Core

`EcoLib.Ecosystems.P2SymbioticSurplus` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `9d36f3eb8718`
- `lean/ViridisStatements/P2/SymbioticSurplus.lean` (SHA-256 `a0ecdf707b32a7ec…`)
- `runs/2026-12-25_P2/proofs/P2.SymbioticSurplus.lean` (SHA-256 `00e01ee7b7c4e234…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-25_P2/certification.json`
Engine run: 2026-12-25_P2
Public since: 2026-12-25

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
The Intelligence Bound (dI/dt <= P*D/(k_B T ln 2)) is a conjecture. Theorems here take its physical premise (a Landauer-type cost) as a hypothesis or definition; solving them proves nothing about the conjecture itself.
-/

/-!
# P2 · re-certification: Symbiotic surplus (the SIB core)

The live Viridis OS Symbiotic surplus kernel audits a coupling between an AI controller `A`
and a living biosphere `E` on one thermodynamic bus. From inputs **declared by its user**
(the Landauer unit `εL = k_B T ln 2`, powers `P`, dissipation fractions `D`, directed
predictive subsidies `Φ`, learning rates `dI`, the housekeeping dissipation `σ_hk`, and an
alignment inner product with two squared norms) it reports a joint learning ceiling, a
mutualism-versus-parasitism verdict and a `cos²Θ` extraction efficiency.

Its formal backing is four theorems of `SymbioticIntelligenceBound.lean` in the archived canon
(github.com/jdhart81/viridis-canon, commit 80d32904d751b45f415e23f872510cc2eddca3ff, sha256
c3b54a741ebcc7e3953dd9e15f2b7a3d1cb3529ae38c9bb8cb884fcfbe5ea938):
`joint_bound_from_partners`, `ness_reciprocity`, `symbiotic_surplus_threshold` and
`cos_sq_extraction_bounded`. This module restates them as one target. Nothing is imported from
or copied wholesale out of the canon file.

The canon writes the kernel's formulas inline. Here they are named (`partnerCeiling`,
`jointCeiling`, `symbioticSurplus`, `extractionEfficiency`); each name unfolds to exactly the
canon expression, so the restated theorems are the canon theorems.

The statement certifies the audit rule **for the declared inputs**. It does not certify the
inputs: that the bus has temperature `T`, that each partner's rate obeys its Intelligence Bound
ceiling plus subsidy, that the subsidies cancel at a steady state, or that `inner² ≤ na·nE`
for a real Fisher–Rao geometry. Those enter as hypotheses and stay assumptions.
-/

namespace ViridisStatements.P2.SymbioticSurplus

/-- Per-partner SIB ceiling: standalone Intelligence Bound `P·D/εL` plus the predictive
subsidy `Φ` received from the other partner (canon hypotheses `hA`, `hE`, inline). -/
noncomputable def partnerCeiling (εL P D Φ : ℝ) : ℝ := P * D / εL + Φ

/-- Joint Intelligence Bound of the coupled pair, `(PA·DA + PE·DE)/εL` (canon conclusion of
`joint_bound_from_partners`, inline). -/
noncomputable def jointCeiling (εL PA DA PE DE : ℝ) : ℝ := (PA * DA + PE * DE) / εL

/-- Net symbiotic surplus: total subsidy minus housekeeping dissipation,
`Δsym = (Φ_EA + Φ_AE) - σ_hk` (canon hypothesis `hdef` of `symbiotic_surplus_threshold`). -/
def symbioticSurplus (Φ_EA Φ_AE σ_hk : ℝ) : ℝ := (Φ_EA + Φ_AE) - σ_hk

/-- Extraction efficiency `cos²Θ = ⟨a,e⟩² / (‖a‖²‖e‖²)`, with `inner = ⟨a,e⟩`, `na = ‖a‖²`,
`nE = ‖e‖²` (canon hypothesis `hdef` of `cos_sq_extraction_bounded`). -/
noncomputable def extractionEfficiency (inner na nE : ℝ) : ℝ := inner ^ 2 / (na * nE)

/-- **Proposed sealed target `P2.SymbioticSurplus`.** The four canon theorems, with their
canon hypotheses, in canon order. -/
def Statement : Prop :=
  -- 1. `joint_bound_from_partners`: cancelling subsidies give the joint ceiling.
  (∀ (εL PA DA PE DE Φ_EA Φ_AE dIA dIE : ℝ),
    0 < εL →
    dIA ≤ partnerCeiling εL PA DA Φ_EA →
    dIE ≤ partnerCeiling εL PE DE Φ_AE →
    Φ_EA + Φ_AE = 0 →
    dIA + dIE ≤ jointCeiling εL PA DA PE DE) ∧
  -- 2. `ness_reciprocity`: conservation plus stationarity force equal and opposite flows.
  (∀ (iA iE dImut : ℝ), iA + iE = dImut → dImut = 0 → iA = -iE) ∧
  -- 3. `symbiotic_surplus_threshold`: mutualism iff the subsidy covers housekeeping.
  (∀ (Φ_EA Φ_AE σ_hk Δsym : ℝ), Δsym = symbioticSurplus Φ_EA Φ_AE σ_hk →
    (0 ≤ Δsym ↔ σ_hk ≤ Φ_EA + Φ_AE)) ∧
  -- 4. `cos_sq_extraction_bounded`: with Cauchy–Schwarz, efficiency lies in `[0, 1]`.
  (∀ (inner na nE cos2 : ℝ), 0 < na → 0 < nE → inner ^ 2 ≤ na * nE →
    cos2 = extractionEfficiency inner na nE → 0 ≤ cos2 ∧ cos2 ≤ 1)

/-! ## Sanity checks

Equality and order on `ℝ` are not decidable, so real-valued checks use `norm_num`; the
arithmetic cores are also checked by `decide` over `ℤ` or `ℕ` with cleared denominators. -/

/-- The names unfold to the canon expressions. -/
example (εL P D Φ : ℝ) : partnerCeiling εL P D Φ = P * D / εL + Φ := rfl
example (εL PA DA PE DE : ℝ) :
    jointCeiling εL PA DA PE DE = (PA * DA + PE * DE) / εL := rfl
example (a b s : ℝ) : symbioticSurplus a b s = (a + b) - s := rfl
example (i a e : ℝ) : extractionEfficiency i a e = i ^ 2 / (a * e) := rfl

/-- The canon's non-vacuity witness for part 1: `εL = 1`, `P = D = 1` for both partners,
`Φ_EA = 1`, `Φ_AE = -1`, `dIA = 2`, `dIE = 0`. The partner ceilings are `2` and `0`, the joint
ceiling is `2`, and the conclusion `2 + 0 ≤ 2` is tight. -/
example : partnerCeiling 1 1 1 1 = 2 ∧ partnerCeiling 1 1 1 (-1) = 0 ∧
    jointCeiling 1 1 1 1 1 = 2 ∧ (2 : ℝ) + 0 ≤ jointCeiling 1 1 1 1 1 := by
  norm_num [partnerCeiling, jointCeiling]

/-- A ceiling with a real temperature scale: `εL = 2`, `PA = 3`, `DA = 1/3`, `PE = 4`,
`DE = 1/2`: joint ceiling `(1 + 2)/2 = 3/2`. -/
example : jointCeiling 2 3 (1/3) 4 (1/2) = 3/2 := by
  norm_num [jointCeiling]

/-- Mutualism: subsidies `Φ_EA = 3`, `Φ_AE = 2`, housekeeping `σ_hk = 4` give surplus `1 ≥ 0`. -/
example : symbioticSurplus 3 2 4 = 1 := by norm_num [symbioticSurplus]

/-- The same surplus by `decide` over `ℤ`: `(3 + 2) - 4 = 1` and `4 ≤ 3 + 2`. -/
example : ((3 + 2) - 4 : ℤ) = 1 ∧ (4 : ℤ) ≤ 3 + 2 := by decide

/-- Parasitism: `Φ_EA = 1`, `Φ_AE = 1`, `σ_hk = 3` give surplus `-1 < 0`, below threshold. -/
example : symbioticSurplus 1 1 3 = -1 ∧ symbioticSurplus 1 1 3 < 0 := by
  norm_num [symbioticSurplus]

/-- Threshold: `Φ_EA + Φ_AE = σ_hk` gives surplus exactly `0`. -/
example : symbioticSurplus (5/2) (1/2) 3 = 0 := by norm_num [symbioticSurplus]

/-- Extraction efficiency: `inner = 1`, `na = nE = 1` saturates at `1` (canon witness);
`inner = 1`, `na = 1`, `nE = 4` (`cos Θ = 1/2`) gives `1/4`. -/
example : extractionEfficiency 1 1 1 = 1 ∧ extractionEfficiency 1 1 4 = 1/4 := by
  norm_num [extractionEfficiency]

/-- The `1/4` case by `decide` over `ℕ`: `1² · 4 = 1 · 4 · 1` (so `1/(1·4) = 1/4`), and the
Cauchy–Schwarz hypothesis `1² ≤ 1 · 4` holds. -/
example : (1 ^ 2 * 4 : ℕ) = 1 * 4 * 1 ∧ (1 ^ 2 : ℕ) ≤ 1 * 4 := by decide

/-! ## Negative controls -/

/-- Reciprocity is needed in part 1: with `Φ_EA = 1`, `Φ_AE = 0` (subsidy not cancelled) the
rates `dIA = 2`, `dIE = 0` meet both partner ceilings but exceed the joint ceiling `1`. -/
example : (2 : ℝ) ≤ partnerCeiling 1 1 1 1 ∧ (0 : ℝ) ≤ partnerCeiling 1 0 0 0 ∧
    ¬ ((2 : ℝ) + 0 ≤ jointCeiling 1 1 1 0 0) := by
  norm_num [partnerCeiling, jointCeiling]

/-- `0 < εL` matters for the reading of part 1: at `εL = 0` Lean's `x / 0 = 0` makes every
ceiling the bare subsidy, so the "Intelligence Bound" term vanishes. -/
example : partnerCeiling 0 5 1 0 = 0 ∧ jointCeiling 0 5 1 5 1 = 0 := by
  norm_num [partnerCeiling, jointCeiling]

/-- Stationarity is needed in part 2: `iA = 1`, `iE = 1` satisfy conservation with
`d/dt I(A;E) = 2 ≠ 0`, and the flows are not equal and opposite. -/
example : ((1 : ℤ) + 1 = 2) ∧ ¬ ((1 : ℤ) = -1) := by decide

/-- Part 3 is a threshold, not "always mutualistic": below threshold the surplus is negative. -/
example : ¬ (0 ≤ symbioticSurplus 1 1 3) := by norm_num [symbioticSurplus]

/-- Cauchy–Schwarz is needed in part 4: `inner = 2`, `na = nE = 1` violates `inner² ≤ na·nE`,
and the "efficiency" is `4 > 1`. -/
example : ¬ ((2 : ℝ) ^ 2 ≤ 1 * 1) ∧ ¬ (extractionEfficiency 2 1 1 ≤ 1) := by
  norm_num [extractionEfficiency]

/-- The statement is about the audit rule, not about any system: a learning rate tied to no
hypothesis can exceed the joint ceiling. With all powers `0` the ceiling is `0` and the rate
`1` is above it. -/
example : ¬ (∀ rate : ℝ, rate ≤ jointCeiling 1 0 0 0 0) := by
  intro h
  have := h 1
  norm_num [jointCeiling] at this

end ViridisStatements.P2.SymbioticSurplus


namespace ViridisStatements.P2.SymbioticSurplus.Proof

open ViridisStatements.P2.SymbioticSurplus

/-- Port of canon `joint_bound_from_partners`. -/
theorem joint_bound_from_partners
    (εL PA DA PE DE Φ_EA Φ_AE dIA dIE : ℝ)
    (_hεL : 0 < εL)
    (hA : dIA ≤ partnerCeiling εL PA DA Φ_EA)
    (hE : dIE ≤ partnerCeiling εL PE DE Φ_AE)
    (hrecip : Φ_EA + Φ_AE = 0) :
    dIA + dIE ≤ jointCeiling εL PA DA PE DE := by
  unfold partnerCeiling at hA hE
  unfold jointCeiling
  have h := add_le_add hA hE
  rw [add_div]
  linarith [h]

/-- Port of canon `ness_reciprocity`. -/
theorem ness_reciprocity (iA iE dImut : ℝ)
    (hcons : iA + iE = dImut) (hstat : dImut = 0) : iA = -iE := by
  linarith

/-- Port of canon `symbiotic_surplus_threshold`. -/
theorem symbiotic_surplus_threshold (Φ_EA Φ_AE σ_hk Δsym : ℝ)
    (hdef : Δsym = symbioticSurplus Φ_EA Φ_AE σ_hk) :
    0 ≤ Δsym ↔ σ_hk ≤ Φ_EA + Φ_AE := by
  unfold symbioticSurplus at hdef
  constructor <;> intro h <;> linarith

/-- Port of canon `cos_sq_extraction_bounded`. -/
theorem cos_sq_extraction_bounded (inner na nE cos2 : ℝ)
    (hna : 0 < na) (hnE : 0 < nE)
    (hcs : inner ^ 2 ≤ na * nE)
    (hdef : cos2 = extractionEfficiency inner na nE) :
    0 ≤ cos2 ∧ cos2 ≤ 1 := by
  unfold extractionEfficiency at hdef
  have hpos : 0 < na * nE := mul_pos hna hnE
  refine ⟨?_, ?_⟩
  · rw [hdef]
    positivity
  · rw [hdef, div_le_one hpos]
    exact hcs

theorem main : ViridisStatements.P2.SymbioticSurplus.Statement :=
  ⟨joint_bound_from_partners, ness_reciprocity,
    symbiotic_surplus_threshold, cos_sq_extraction_bounded⟩

end ViridisStatements.P2.SymbioticSurplus.Proof
