import Mathlib

/-!
# Commons and Fair Shares: A Lean Proof that Proportional Sharing Balances the Budget and Leaves No Member Worse Off

`EcoLib.Foundations.P13ProportionalShare` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `55cbf2bce68e`
- `lean/ViridisStatements/P13/ProportionalShare.lean` (SHA-256 `1e3b491bbbef9988…`)
- `runs/2026-12-23_P13/proofs/P13.ProportionalShare.lean` (SHA-256 `14d1236188ad80c4…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-23_P13/certification.json`
Engine run: 2026-12-23_P13
Public since: 2026-12-23

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P13 · Proportional benefit sharing

Model: a co-op of `n` members; member `j` contributes `c j ≥ 0`, with total `C = ∑ j, c j > 0`,
and the co-op earns a value `V ≥ 0` measured in the same unit as the contributions. The
proportional rule pays member `i` the share `share V c i = V * c i / C`.

`Statement` (for every `n`, `c` with `0 ≤ c j`, `0 < ∑ j, c j`, and `0 ≤ V`):
1. budget balance: `∑ i, share V c i = V`;
2. monotone: if `c i ≤ c j` then `share V c i ≤ share V c j`;
3. nobody loses: if `∑ j, c j ≤ V` then `c i ≤ share V c i` for every `i`.

This is the proportional rule of the cost- and surplus-sharing literature (Moulin). It is
arithmetic over real numbers only: the rule ignores need and any effort not counted in `c`, and
no claim is made about any real co-op, payment scheme or social outcome.
-/

namespace ViridisStatements.P13.ProportionalShare

/-- Proportional share of member `i` in value `V` given contributions `c`. -/
noncomputable def share {n : ℕ} (V : ℝ) (c : Fin n → ℝ) (i : Fin n) : ℝ :=
  V * c i / ∑ j, c j

/-- **Proposed sealed target `P13.ProportionalShare`.** -/
def Statement : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ) (V : ℝ), (∀ j, 0 ≤ c j) → 0 < ∑ j, c j → 0 ≤ V →
    -- 1. budget balance
    (∑ i, share V c i = V) ∧
    -- 2. monotone
    (∀ i j, c i ≤ c j → share V c i ≤ share V c j) ∧
    -- 3. nobody loses
    (∑ j, c j ≤ V → ∀ i, c i ≤ share V c i)

/-! ## Sanity checks -/

/-- Witness: contributions `1` and `3` with `V = 8` give shares `2` and `6`. -/
example : share (n := 2) 8 ![1, 3] 0 = 2 ∧ share (n := 2) 8 ![1, 3] 1 = 6 := by
  norm_num [share, Fin.sum_univ_two]

/-- Witness: the shares add up to `V = 8` and each member gets back at least what they put in. -/
example : ∑ i, share (n := 2) 8 ![1, 3] i = 8 ∧
    (1 : ℝ) ≤ share (n := 2) 8 ![1, 3] 0 ∧ (3 : ℝ) ≤ share (n := 2) 8 ![1, 3] 1 := by
  norm_num [share, Fin.sum_univ_two]

/-- Negative control: an equal split `V / n` of `V = 4.4` between contributions `1` and `3` pays
`2.2` each, so the second member loses `0.8` even though `V ≥ C = 4`; part 3 fails for the equal
split. -/
example : (4.4 : ℝ) / 2 = 2.2 ∧ (4 : ℝ) ≤ 4.4 ∧ (4.4 : ℝ) / 2 < 3 ∧ 3 - (4.4 : ℝ) / 2 = 0.8 := by
  norm_num

/-- The proportional rule passes the same case: `V = 4.4`, contributions `1` and `3` give shares
`1.1` and `3.3`, each at least the contribution. -/
example : share (n := 2) 4.4 ![1, 3] 0 = 1.1 ∧ share (n := 2) 4.4 ![1, 3] 1 = 3.3 := by
  norm_num [share, Fin.sum_univ_two]

/-- Negative control for part 3's hypothesis: with `V = 2 < C = 4`, the member who put in `3`
gets back only `1.5`. -/
example : share (n := 2) 2 ![1, 3] 1 < 3 := by
  norm_num [share, Fin.sum_univ_two]

end ViridisStatements.P13.ProportionalShare


namespace ViridisStatements.P13.ProportionalShare.Proof

open ViridisStatements.P13.ProportionalShare

/-- Part 1: the shares add up to `V`. -/
theorem budget_balance {n : ℕ} (c : Fin n → ℝ) (V : ℝ) (hC : 0 < ∑ j, c j) :
    ∑ i, share V c i = V := by
  unfold share
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

/-- Part 2: a larger contribution never earns a smaller share. -/
theorem monotone_share {n : ℕ} (c : Fin n → ℝ) (V : ℝ) (hC : 0 < ∑ j, c j) (hV : 0 ≤ V)
    (i j : Fin n) (hij : c i ≤ c j) : share V c i ≤ share V c j := by
  unfold share
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij hV) hC.le

/-- Part 3: if the co-op earns at least the total contribution, nobody loses. -/
theorem nobody_loses {n : ℕ} (c : Fin n → ℝ) (V : ℝ) (hc : ∀ j, 0 ≤ c j)
    (hC : 0 < ∑ j, c j) (hCV : ∑ j, c j ≤ V) (i : Fin n) : c i ≤ share V c i := by
  unfold share
  rw [le_div_iff₀ hC]
  exact mul_le_mul_of_nonneg_left hCV (hc i) |>.trans_eq (mul_comm _ _)

/-- Converse of part 3 (not part of the sealed statement): if no member loses, then the
co-op's value covers the total contribution. Sum the inequalities and use budget balance. -/
theorem covers_of_nobody_loses {n : ℕ} (c : Fin n → ℝ) (V : ℝ) (hC : 0 < ∑ j, c j)
    (h : ∀ i, c i ≤ share V c i) : ∑ j, c j ≤ V := by
  calc ∑ j, c j ≤ ∑ j, share V c j := Finset.sum_le_sum fun j _ => h j
    _ = V := budget_balance c V hC

/-- Negative control: `0 ≤ c j` is needed for part 3. With contributions `-1` and `3`
(total `2`) and `V = 4 ≥ 2`, the first member's share is `-2 < -1`. -/
example : share (n := 2) 4 ![-1, 3] 0 < -1 := by
  norm_num [share, Fin.sum_univ_two]

theorem main : ViridisStatements.P13.ProportionalShare.Statement := by
  intro n c V hc hC hV
  exact ⟨budget_balance c V hC, monotone_share c V hC hV,
    fun hCV i => nobody_loses c V hc hC hCV i⟩

end ViridisStatements.P13.ProportionalShare.Proof
