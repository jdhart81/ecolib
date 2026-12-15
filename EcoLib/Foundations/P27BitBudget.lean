import Mathlib

/-!
# The Compute-Regeneration Ledger, II: A Lean Proof of the Bit Budget Implied by an Energy Floor

`EcoLib.Foundations.P27BitBudget` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `ff1af057224b`
- `lean/ViridisStatements/P27/BitBudget.lean` (SHA-256 `1573000790b8f535…`)
- `runs/2026-12-15_P27/proofs/P27.BitBudget.lean` (SHA-256 `1a73cf8d831e2f69…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-15_P27/certification.json`
Engine run: 2026-12-15_P27
Public since: 2026-12-15

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
The Intelligence Bound (dI/dt <= P*D/(k_B T ln 2)) is a conjecture. Theorems here take its physical premise (a Landauer-type cost) as a hypothesis or definition; solving them proves nothing about the conjecture itself.
-/

/-!
# P27 · Bits allowed by an energy budget

Model: erasing one bit costs at least `eps > 0` units of energy. The floor `eps` is an *input* to
the model (for example the Landauer floor `k_B T ln 2`, about `2.87e-21 J` at `300 K`); nothing
below derives it from physics. A computation that erases `n` bits using energy `E` therefore
satisfies `n * eps ≤ E`. With `maxBits eps E = E / eps`:

`Statement` (for all reals `eps, E, P, tau` with `0 < eps`, `0 ≤ P`, `0 ≤ tau`, and natural `n`):
1. energy budget: `n * eps ≤ E → n ≤ maxBits eps E`;
2. power budget: `n * eps ≤ P * tau → n ≤ maxBits eps (P * tau)`
   (power `P` sustained for time `tau`);
3. doubling: `maxBits eps (2 * E) = 2 * maxBits eps E`.

This is arithmetic of real division only. No claim is made that any physical floor holds, about
the value of `eps` for any device, or about the Intelligence Bound (Hart 2025), which stays a
conjecture.
-/

namespace ViridisStatements.P27.BitBudget

/-- The largest number of bit erasures energy `E` can pay for at a floor of `eps` per bit. -/
noncomputable def maxBits (eps E : ℝ) : ℝ := E / eps

/-- **Proposed sealed target `P27.BitBudget`.** -/
def Statement : Prop :=
  ∀ (eps E P tau : ℝ) (n : ℕ), 0 < eps → 0 ≤ P → 0 ≤ tau →
    -- 1. energy budget
    ((n : ℝ) * eps ≤ E → (n : ℝ) ≤ maxBits eps E) ∧
    -- 2. power budget over a time window
    ((n : ℝ) * eps ≤ P * tau → (n : ℝ) ≤ maxBits eps (P * tau)) ∧
    -- 3. doubling the energy doubles the bound
    maxBits eps (2 * E) = 2 * maxBits eps E

/-! ## Sanity checks -/

/-- Landauer-scale witness: at `eps = 2.9e-21 J` (about `k_B T ln 2` at `300 K`, rounded up) one
joule pays for between `3.4e20` and `3.5e20` bit erasures (`1 / 2.9e-21 ≈ 3.448e20`). -/
example : (3.4e20 : ℝ) < maxBits 2.9e-21 1 ∧ maxBits 2.9e-21 1 < 3.5e20 := by
  norm_num [maxBits]

/-- The same count in exact integer arithmetic, checked by `decide`: `⌊10^22 / 29⌋` is
`344827586206896551724`, and that many erasures at `29e-22 J` fit in `1 J` while one more does
not. -/
example : (10 ^ 22 : ℕ) / 29 = 344827586206896551724 ∧
    344827586206896551724 * 29 ≤ (10 ^ 22 : ℕ) ∧
    (10 ^ 22 : ℕ) < 344827586206896551725 * 29 := by
  decide

/-- Part 2 witness: `1 W` for `1 s` at `eps = 1/4` pays for at most `4` erasures, and `4` fit. -/
example : maxBits (1/4) (1 * 1) = 4 ∧ ((4 : ℕ) : ℝ) * (1/4) ≤ 1 * 1 := by
  norm_num [maxBits]

/-- Part 3 witness: doubling `3 J` at `eps = 1/2` doubles the bound from `6` to `12`. -/
example : maxBits (1/2) (2 * 3) = 12 ∧ maxBits (1/2) 3 = 6 := by
  norm_num [maxBits]

/-- Negative control: with no floor (`eps = 0`) every `n` satisfies `n * 0 ≤ E` for `E ≥ 0`, so
energy bounds nothing; and part 1 then fails (here `n = 1`, `E = 0`, where Lean's `0 / 0 = 0`).
The hypothesis `0 < eps` cannot be dropped. -/
example : (∀ n : ℕ, (n : ℝ) * 0 ≤ 0) ∧ ¬ (((1 : ℕ) : ℝ) ≤ maxBits 0 0) := by
  norm_num [maxBits]

end ViridisStatements.P27.BitBudget


namespace ViridisStatements.P27.BitBudget.Proof

open ViridisStatements.P27.BitBudget

/-- Part 1 (and, with `E = P * tau`, part 2): a budget `n * eps ≤ E` gives `n ≤ E / eps`. -/
lemma le_maxBits {eps E : ℝ} {n : ℕ} (heps : 0 < eps) (h : (n : ℝ) * eps ≤ E) :
    (n : ℝ) ≤ maxBits eps E := by
  unfold maxBits
  rw [le_div_iff₀ heps]
  exact h

/-- Part 3: `maxBits` is linear in the energy, so doubling `E` doubles it. -/
lemma maxBits_two_mul (eps E : ℝ) : maxBits eps (2 * E) = 2 * maxBits eps E := by
  unfold maxBits
  ring

theorem main : ViridisStatements.P27.BitBudget.Statement := by
  intro eps E P tau n heps _hP _htau
  exact ⟨fun h => le_maxBits heps h, fun h => le_maxBits heps h, maxBits_two_mul eps E⟩

end ViridisStatements.P27.BitBudget.Proof
