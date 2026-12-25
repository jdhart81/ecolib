import Mathlib

/-!
# The Compute-Regeneration Ledger, III: A Lean Proof of the Minimum Regenerative Investment that Offsets Compute

`EcoLib.Foundations.P27NetRegenerative` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `c402bafb282a`
- `lean/ViridisStatements/P27/NetRegenerative.lean` (SHA-256 `c8c1a36c959e69d5…`)
- `runs/2026-12-24_P27/proofs/P27.NetRegenerative.lean` (SHA-256 `541d7837a271f8e1…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-24_P27/certification.json`
Engine run: 2026-12-24_P27
Public since: 2026-12-24

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
The Intelligence Bound (dI/dt <= P*D/(k_B T ln 2)) is a conjecture. Theorems here take its physical premise (a Landauer-type cost) as a hypothesis or definition; solving them proves nothing about the conjecture itself.
-/

/-!
# P27 · Regenerative investment that offsets compute

Model: a compute budget uses energy `E ≥ 0` at carbon intensity `c ≥ 0`, so it emits `c * E`.
A regenerative investment `I ≥ 0` removes `rho * I` at a removal rate `rho > 0` per unit
invested. The budget is *net-regenerative* when removals cover emissions, `c * E ≤ rho * I`.
The minimum investment is `istar c E rho = c * E / rho`.

`Statement` (for all reals `E, c, rho, I` with `0 ≤ E`, `0 ≤ c`, `0 < rho`, `0 ≤ I`):
1. threshold: `netRegenerative E c rho I ↔ istar c E rho ≤ I`;
2. more energy needs no less investment: `E ≤ E' → istar c E rho ≤ istar c E' rho`;
3. a better removal rate needs no more investment: `rho ≤ rho' → istar c E rho' ≤ istar c E rho`.

This is arithmetic of real division only. The carbon intensity `c` and the removal rate `rho` are
measured inputs with their own uncertainty; no claim is made that any removal is real, permanent
or additional (see P16, P26), or about the Intelligence Bound (Hart 2025).
-/

namespace ViridisStatements.P27.NetRegenerative

/-- A compute budget of energy `E` at carbon intensity `c` is net-regenerative under investment
`I` with removal rate `rho` when removals `rho * I` cover emissions `c * E`. -/
def netRegenerative (E c rho I : ℝ) : Prop := c * E ≤ rho * I

/-- The minimum regenerative investment that offsets emissions `c * E` at removal rate `rho`. -/
noncomputable def istar (c E rho : ℝ) : ℝ := c * E / rho

/-- **Proposed sealed target `P27.NetRegenerative`.** -/
def Statement : Prop :=
  ∀ (E c rho I : ℝ), 0 ≤ E → 0 ≤ c → 0 < rho → 0 ≤ I →
    -- 1. net-regenerative exactly at or above the minimum investment
    (netRegenerative E c rho I ↔ istar c E rho ≤ I) ∧
    -- 2. the minimum investment rises with energy
    (∀ E' : ℝ, E ≤ E' → istar c E rho ≤ istar c E' rho) ∧
    -- 3. the minimum investment falls as the removal rate rises
    (∀ rho' : ℝ, rho ≤ rho' → istar c E rho' ≤ istar c E rho)

/-! ## Sanity checks -/

/-- Worked example: `E = 1 GWh = 1000 MWh`, `c = 0.4 tCO2/MWh` (so `400 t`), `rho = 0.02 t` per
dollar: the minimum investment is `20,000` dollars, which is net-regenerative, and `19,999` is not. -/
example : istar 0.4 1000 0.02 = 20000 ∧ netRegenerative 1000 0.4 0.02 20000 ∧
    ¬ netRegenerative 1000 0.4 0.02 19999 := by
  norm_num [istar, netRegenerative]

/-- The same figure in exact integer units, checked by `decide`: `400 t` at `2 t` per hundred
dollars is `20,000` dollars, `20,000` dollars removes `400 t`, and `19,999` removes less. -/
example : 400 * 100 / 2 = (20000 : ℕ) ∧ 400 * 100 ≤ 2 * (20000 : ℕ) ∧
    ¬ (400 * 100 ≤ 2 * (19999 : ℕ)) := by
  decide

/-- Part 2 and 3 witnesses: doubling the energy doubles `istar`; doubling `rho` halves it. -/
example : istar 0.4 2000 0.02 = 40000 ∧ istar 0.4 1000 0.04 = 10000 := by
  norm_num [istar]

/-- Negative control: with `rho = 0` (an investment that removes nothing) no investment offsets
positive emissions, yet Lean's junk value `istar 0.4 1000 0 = 0` would pass the threshold test,
so part 1 fails without `0 < rho`. -/
example : (∀ I : ℝ, ¬ netRegenerative 1000 0.4 0 I) ∧ istar 0.4 1000 0 ≤ 0 ∧
    ¬ netRegenerative 1000 0.4 0 0 := by
  refine ⟨fun I => ?_, ?_, ?_⟩ <;> norm_num [istar, netRegenerative]

end ViridisStatements.P27.NetRegenerative


namespace ViridisStatements.P27.NetRegenerative.Proof

open ViridisStatements.P27.NetRegenerative

/-- Part 1: removals cover emissions exactly when the investment reaches `c * E / rho`. -/
theorem threshold (E c rho I : ℝ) (hrho : 0 < rho) :
    netRegenerative E c rho I ↔ istar c E rho ≤ I := by
  unfold netRegenerative istar
  rw [div_le_iff₀ hrho, mul_comm I rho]

/-- Part 2: the minimum investment is monotone in energy. -/
theorem mono_energy (E c rho E' : ℝ) (hc : 0 ≤ c) (hrho : 0 < rho) (h : E ≤ E') :
    istar c E rho ≤ istar c E' rho := by
  unfold istar
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc) hrho.le

/-- Part 3: the minimum investment is antitone in the removal rate. -/
theorem anti_rate (E c rho rho' : ℝ) (hE : 0 ≤ E) (hc : 0 ≤ c) (hrho : 0 < rho)
    (h : rho ≤ rho') : istar c E rho' ≤ istar c E rho := by
  unfold istar
  exact div_le_div_of_nonneg_left (mul_nonneg hc hE) hrho h

theorem main : ViridisStatements.P27.NetRegenerative.Statement := by
  intro E c rho I hE hc hrho _hI
  exact ⟨threshold E c rho I hrho,
    fun E' h => mono_energy E c rho E' hc hrho h,
    fun rho' h => anti_rate E c rho rho' hE hc hrho h⟩

end ViridisStatements.P27.NetRegenerative.Proof
