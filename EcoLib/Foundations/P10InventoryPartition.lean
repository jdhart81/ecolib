import Mathlib

/-!
# Inventory Arithmetic for Greenhouse-Gas Ledgers: A Lean Proof of the Scope Partition, Additivity, Monotonicity and Unit Scaling

`EcoLib.Foundations.P10InventoryPartition` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `59f5f25dc6e0`
- `lean/ViridisStatements/P10/InventoryPartition.lean` (SHA-256 `84bb6f0fe49f2ebf…`)
- `runs/2026-12-08_P10/proofs/P10.InventoryPartition.lean` (SHA-256 `be3d1d0f1690c15e…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-08_P10/certification.json`
Engine run: 2026-12-08_P10
Public since: 2026-12-08

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P10 · Inventory partition: the accounting identity of a GHG inventory

An inventory over a finite set `s` of activities, with activity amounts `a i` and emission
factors `f i`, is the sum `total s a f = ∑ i ∈ s, a i * f i` (activity times factor, summed over
activities). This is the accounting identity the Viridis GHG Ledger applies when it turns
activity data into a Scope 1, 2 and 3 inventory.

`Statement`: for every type of activities `ι` with decidable equality, a conjunction of four parts.
1. Scope partition. For every `s`, `a`, `f` and every `scope : ι → Fin 3`, the total equals the
   sum over `j : Fin 3` of the totals over `s.filter (fun i => scope i = j)`.
2. Additivity. For disjoint `s` and `t`, `total (s ∪ t) a f = total s a f + total t a f`.
3. Sign and monotonicity. If `0 ≤ a i` and `0 ≤ f i` for all `i ∈ s` then `0 ≤ total s a f`;
   if `0 ≤ a i` and `f i ≤ f' i` for all `i ∈ s` then `total s a f ≤ total s a f'`.
4. Unit scaling. For every real `u`, `total s a (fun i => u * f i) = u * total s a f`.

This is arithmetic about the definitions below. It certifies no emission factor, no activity
datum and no scope assignment; `scope` is an arbitrary function and `Fin 3` indexes Scope 1, 2
and 3 as `0`, `1`, `2`.
-/

namespace ViridisStatements.P10.InventoryPartition

/-- Inventory total: activity amount times emission factor, summed over the activities `s`. -/
def total {ι : Type} (s : Finset ι) (a f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, a i * f i

/-- **Proposed sealed target `P10.InventoryPartition`.** -/
def Statement : Prop :=
  ∀ (ι : Type) [DecidableEq ι],
    -- (1) scope partition
    (∀ (s : Finset ι) (a f : ι → ℝ) (scope : ι → Fin 3),
        total s a f = ∑ j : Fin 3, total (s.filter (fun i => scope i = j)) a f) ∧
    -- (2) additivity over disjoint sets of activities
    (∀ (s t : Finset ι) (a f : ι → ℝ), Disjoint s t →
        total (s ∪ t) a f = total s a f + total t a f) ∧
    -- (3) sign and monotonicity in the factors
    ((∀ (s : Finset ι) (a f : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, 0 ≤ f i) →
        0 ≤ total s a f) ∧
      (∀ (s : Finset ι) (a f f' : ι → ℝ), (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, f i ≤ f' i) →
        total s a f ≤ total s a f')) ∧
    -- (4) unit scaling of every factor
    (∀ (s : Finset ι) (a f : ι → ℝ) (u : ℝ),
        total s a (fun i => u * f i) = u * total s a f)

/-! ## Sanity checks

Over `ℝ` these cannot be closed by `decide` (real equality is not decidable), so they are closed
by `norm_num` / `simp` after unfolding, as in the other sealed modules over `ℝ`.

Worked example: activity `0` is 1000 kWh of grid electricity at `2/5` kg CO2e per kWh (Scope 2,
index `1`); activity `1` is 100 L of diesel at `27/10` kg CO2e per L (Scope 1, index `0`). -/

/-- Activity amounts of the worked example. -/
def exAmount : Fin 2 → ℝ := ![1000, 100]

/-- Emission factors of the worked example (kg CO2e per unit). -/
noncomputable def exFactor : Fin 2 → ℝ := ![2 / 5, 27 / 10]

/-- Scope assignment of the worked example: grid electricity is Scope 2 (index `1`), diesel is
Scope 1 (index `0`); nothing is Scope 3 (index `2`). -/
def exScope : Fin 2 → Fin 3 := ![1, 0]

/-- The worked inventory: `1000 * 2/5 + 100 * 27/10 = 400 + 270 = 670` kg. -/
example : total Finset.univ exAmount exFactor = 670 := by
  norm_num [total, Fin.sum_univ_two, exAmount, exFactor]

/-- Its scope totals are `270` (Scope 1), `400` (Scope 2) and `0` (Scope 3), summing to `670`. -/
example :
    total (Finset.univ.filter (fun i => exScope i = 0)) exAmount exFactor = 270 ∧
    total (Finset.univ.filter (fun i => exScope i = 1)) exAmount exFactor = 400 ∧
    total (Finset.univ.filter (fun i => exScope i = 2)) exAmount exFactor = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [total, Finset.sum_filter, Fin.sum_univ_two, exAmount, exFactor, exScope] <;> norm_num

/-- Unit scaling on the worked example: converting kg to tonnes (`u = 1/1000`) gives `67/100` t. -/
example : total Finset.univ exAmount (fun i => (1 / 1000 : ℝ) * exFactor i) = 67 / 100 := by
  norm_num [total, Fin.sum_univ_two, exAmount, exFactor]

/-- Negative control for part 3: monotonicity fails when an amount may be negative (a refund
booked as a negative activity). With `a = -1`, raising the factor from `f = 1` to `f' = 2`
lowers the total from `-1` to `-2`. -/
example : total (Finset.univ : Finset (Fin 1)) (fun _ => -1) (fun _ => 2) <
    total (Finset.univ : Finset (Fin 1)) (fun _ => -1) (fun _ => 1) := by
  norm_num [total]

/-- Negative control for part 2: additivity needs disjointness. Counting the same activity in
both `s` and `t` gives `total (s ∪ t) = 670`, but `total s + total t = 1340`. -/
example : total (Finset.univ ∪ Finset.univ) exAmount exFactor ≠
    total Finset.univ exAmount exFactor + total Finset.univ exAmount exFactor := by
  norm_num [total, Fin.sum_univ_two, exAmount, exFactor]

end ViridisStatements.P10.InventoryPartition


namespace ViridisStatements.P10.InventoryPartition.Proof

open ViridisStatements.P10.InventoryPartition

/-- Scope partition: the total splits into the three scope totals. -/
theorem scope_partition {ι : Type} [DecidableEq ι] (s : Finset ι) (a f : ι → ℝ)
    (scope : ι → Fin 3) :
    total s a f = ∑ j : Fin 3, total (s.filter (fun i => scope i = j)) a f := by
  unfold total
  exact (Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.univ) (g := scope)
    (fun _ _ => Finset.mem_univ _) (fun i => a i * f i)).symm

/-- Additivity over disjoint activity sets. -/
theorem additivity {ι : Type} [DecidableEq ι] (s t : Finset ι) (a f : ι → ℝ)
    (h : Disjoint s t) : total (s ∪ t) a f = total s a f + total t a f := by
  unfold total
  exact Finset.sum_union h

/-- Nonnegative amounts and factors give a nonnegative total. -/
theorem nonneg {ι : Type} (s : Finset ι) (a f : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ total s a f := by
  unfold total
  exact Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hf i hi)

/-- With nonnegative amounts, the total is monotone in the factors. -/
theorem mono {ι : Type} (s : Finset ι) (a f f' : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, f i ≤ f' i) : total s a f ≤ total s a f' := by
  unfold total
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (ha i hi)

/-- Scaling every factor by `u` scales the total by `u`. -/
theorem scaling {ι : Type} (s : Finset ι) (a f : ι → ℝ) (u : ℝ) :
    total s a (fun i => u * f i) = u * total s a f := by
  unfold total
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem main : ViridisStatements.P10.InventoryPartition.Statement := by
  intro ι _
  exact ⟨scope_partition, additivity, ⟨nonneg, mono⟩, scaling⟩

end ViridisStatements.P10.InventoryPartition.Proof
