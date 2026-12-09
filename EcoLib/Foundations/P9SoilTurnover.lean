import Mathlib

/-!
# One-Pool Soil Carbon Turnover in Lean: Steady State, Geometric Approach and Sensitivity

`EcoLib.Foundations.P9SoilTurnover` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `9565c8c28c80`
- `lean/ViridisStatements/P9/SoilTurnover.lean` (SHA-256 `5c1866574106f510…`)
- `runs/2026-12-09_P9/proofs/P9.SoilTurnover.lean` (SHA-256 `9110331fa9d070c2…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-09_P9/certification.json`
Engine run: 2026-12-09_P9
Public since: 2026-12-09

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P9 · Soil turnover: steady state and geometric approach of a one-pool model

Model (an assumption about soils, not a result): the soil carbon stock `C` of a site changes once
a year by `C' = C + I - k * C`, with a constant yearly carbon input `I ≥ 0` and a constant
fraction `k` of the stock decomposed each year, `0 < k ≤ 1` (single pool, first-order decay; Jenny
1941, Olson 1963). The input `I` and the rate `k` are field quantities supplied from outside; the
module says nothing about their values. It is about the yearly recursion only, not a
continuous-time model.

Definitions:
* `step k I C = C + I - k * C`, one year of the model;
* `stock k I n C = (step k I)^[n] C`, the stock after `n` years from the initial stock `C`;
* `steady k I = I / k`, the candidate steady state.

`Statement`, each part for all real `k`, `I` with `0 < k`, `k ≤ 1` and `0 ≤ I`:
1. steady state: `step k I (steady k I) = steady k I`;
2. closed form: `stock k I n C - steady k I = (1 - k) ^ n * (C - steady k I)`;
3. monotone approach: `|stock k I n C - steady k I| ≤ |C - steady k I|`, and if
   `C ≤ steady k I` then `stock k I n C ≤ stock k I (n + 1) C ≤ steady k I`;
4. sensitivity: the steady state rises strictly with the input, and for `0 < I` falls strictly
   with the turnover rate.
-/

namespace ViridisStatements.P9.SoilTurnover

/-- One year of the one-pool model: input `I` added, a fraction `k` of the stock `C` decomposed. -/
def step (k I C : ℝ) : ℝ :=
  C + I - k * C

/-- The stock after `n` years starting from the stock `C`. -/
def stock (k I : ℝ) (n : ℕ) (C : ℝ) : ℝ :=
  (step k I)^[n] C

/-- The steady state `I / k`. -/
noncomputable def steady (k I : ℝ) : ℝ :=
  I / k

/-- **Proposed sealed target `P9.SoilTurnover`.** Four parts, each for all real `k`, `I` with
`0 < k ≤ 1` and `0 ≤ I`: (1) `I / k` is a fixed point of the yearly step; (2) the gap to it
after `n` years is `(1 - k) ^ n` times the initial gap; (3) the gap never grows, and a stock at
or below the steady state rises every year without passing it; (4) the steady state rises with
the input and, for positive input, falls with the turnover rate. -/
def Statement : Prop :=
  -- (1) steady state
  (∀ k I : ℝ, 0 < k → k ≤ 1 → 0 ≤ I →
      step k I (steady k I) = steady k I) ∧
  -- (2) closed form
  (∀ k I : ℝ, 0 < k → k ≤ 1 → 0 ≤ I →
      ∀ (n : ℕ) (C : ℝ), stock k I n C - steady k I = (1 - k) ^ n * (C - steady k I)) ∧
  -- (3) monotone approach
  (∀ k I : ℝ, 0 < k → k ≤ 1 → 0 ≤ I →
      ∀ (n : ℕ) (C : ℝ),
        |stock k I n C - steady k I| ≤ |C - steady k I| ∧
        (C ≤ steady k I →
          stock k I n C ≤ stock k I (n + 1) C ∧ stock k I (n + 1) C ≤ steady k I)) ∧
  -- (4) sensitivity
  (∀ k I : ℝ, 0 < k → k ≤ 1 → 0 ≤ I →
      (∀ I' : ℝ, I < I' → steady k I < steady k I') ∧
      (∀ k' : ℝ, k < k' → 0 < I → steady k' I < steady k I))

/-! ## Sanity checks

Over `ℝ` equality is not decidable, so the checks on the definitions are closed by `norm_num`
after unfolding, as in the other sealed modules over `ℝ`. The same arithmetic is then repeated
over `ℤ`, with denominators cleared, and closed by `decide`. -/

/-- Witness: `k = 1/2`, `I = 1` gives the steady state `1 / (1/2) = 2`. -/
example : steady (1 / 2) 1 = 2 := by
  norm_num [steady]

/-- Witness: from `C = 0` with `k = 1/2`, `I = 1` the stocks after one and two years are `1`
and `3/2`. -/
example : stock (1 / 2) 1 1 0 = 1 ∧ stock (1 / 2) 1 2 0 = 3 / 2 := by
  refine ⟨?_, ?_⟩ <;> norm_num [stock, step]

/-- Witness for the closed form at `n = 1`: `1 - 2 = (1/2) * (0 - 2)`. -/
example : stock (1 / 2) 1 1 0 - steady (1 / 2) 1 = (1 - 1 / 2) ^ 1 * (0 - steady (1 / 2) 1) := by
  norm_num [stock, step, steady]

/-- Witness for part 3: from `C = 0 ≤ 2` the stocks `0, 1, 3/2` rise and stay at most `2`. -/
example : stock (1 / 2) 1 0 0 ≤ stock (1 / 2) 1 1 0 ∧ stock (1 / 2) 1 1 0 ≤ stock (1 / 2) 1 2 0 ∧
    stock (1 / 2) 1 2 0 ≤ steady (1 / 2) 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [stock, step, steady]

/-- Negative control: part 3 needs `k ≤ 1`. With `k = 2`, `I = 1` the steady state is `1/2`, and
from `C = 0 ≤ 1/2` the stocks are `1`, then `0`: the first year overshoots the steady state and
the second year falls, so the approach is not monotone. -/
example : steady 2 1 = 1 / 2 ∧ stock 2 1 1 0 = 1 ∧ stock 2 1 2 0 = 0 ∧
    steady 2 1 < stock 2 1 1 0 ∧ stock 2 1 2 0 < stock 2 1 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [stock, step, steady]

/-- Negative control: the second half of part 4 needs `0 < I`. With `I = 0` the steady state is
`0` for every rate, so it does not fall strictly from `k = 1/2` to `k = 1`. -/
example : steady 1 0 = steady (1 / 2) 0 := by
  simp [steady]

/-- Integer mirror of the witnesses, closed by `decide` (rational `decide` does not reduce in
the kernel, so the stock is counted in half-units `D = 2 * C`, the input is `2` half-units and the
step is `D + 2 - D / 2`, exact on the even values used). The steady state `4` half-units (`= 2`) is
a fixed point, and from `D = 0` the stocks are `2` and `3` half-units (`1` and `3/2`), with gap
`2 - 4 = (0 - 4) / 2` after one year. -/
example : (4 : ℤ) + 2 - 4 / 2 = 4 ∧ (0 : ℤ) + 2 - 0 / 2 = 2 ∧ (2 : ℤ) + 2 - 2 / 2 = 3 ∧
    (2 : ℤ) - 4 = (0 - 4) / 2 ∧ (0 : ℤ) ≤ 2 ∧ (2 : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 4 := by
  decide

/-- Integer mirror of the negative control, closed by `decide`: with `k = 2`, `I = 1` the step is
`C + 1 - 2 * C`; from `0` the stocks are `1` and `0`. The first is above the steady state `1/2`
(that is, `1 < 2 * 1`) and the second is below the first. -/
example : (0 : ℤ) + 1 - 2 * 0 = 1 ∧ (1 : ℤ) + 1 - 2 * 1 = 0 ∧ (1 : ℤ) < 2 * 1 ∧ (0 : ℤ) < 1 := by
  decide

end ViridisStatements.P9.SoilTurnover


namespace ViridisStatements.P9.SoilTurnover.Proof

open ViridisStatements.P9.SoilTurnover

/-- One step shrinks the gap to the steady state by the factor `1 - k`. -/
lemma step_gap (k I C : ℝ) (hk : 0 < k) :
    step k I C - steady k I = (1 - k) * (C - steady k I) := by
  unfold step steady
  field_simp
  ring

/-- Closed form of the gap after `n` years. -/
lemma stock_gap (k I : ℝ) (hk : 0 < k) :
    ∀ (n : ℕ) (C : ℝ), stock k I n C - steady k I = (1 - k) ^ n * (C - steady k I) := by
  intro n
  induction n with
  | zero => intro C; simp [stock]
  | succ n ih =>
    intro C
    have h : stock k I (n + 1) C = stock k I n (step k I C) := by
      simp only [stock, Function.iterate_succ_apply]
    rw [h, ih, step_gap k I C hk]
    ring

theorem main : ViridisStatements.P9.SoilTurnover.Statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k I hk _ _
    have := step_gap k I (steady k I) hk
    linarith [this]
  · intro k I hk _ _
    exact stock_gap k I hk
  · intro k I hk hk1 _ n C
    have h0 : 0 ≤ 1 - k := by linarith
    have h1 : 1 - k ≤ 1 := by linarith
    have hp0 : 0 ≤ (1 - k) ^ n := pow_nonneg h0 n
    have hp1 : (1 - k) ^ n ≤ 1 := pow_le_one₀ h0 h1
    have gn := stock_gap k I hk n C
    have gn1 := stock_gap k I hk (n + 1) C
    refine ⟨?_, ?_⟩
    · rw [gn, abs_mul, abs_of_nonneg hp0]
      exact mul_le_of_le_one_left (abs_nonneg _) hp1
    · intro hC
      have hd : C - steady k I ≤ 0 := by linarith
      rw [pow_succ] at gn1
      constructor
      · -- stock (n+1) - stock n = (1-k)^n * (C - s) * ((1-k) - 1) = (1-k)^n * k * (s - C) ≥ 0
        have : stock k I (n + 1) C - stock k I n C
            = (1 - k) ^ n * k * (steady k I - C) := by
          linarith [gn, gn1]
        have : 0 ≤ (1 - k) ^ n * k * (steady k I - C) :=
          mul_nonneg (mul_nonneg hp0 hk.le) (by linarith)
        linarith
      · have : (1 - k) ^ n * (1 - k) * (C - steady k I) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp0 h0) hd
        linarith
  · intro k I hk _ _
    refine ⟨?_, ?_⟩
    · intro I' hI
      unfold steady
      exact div_lt_div_of_pos_right hI hk
    · intro k' hk' hI
      unfold steady
      exact div_lt_div_of_pos_left hI hk hk'

end ViridisStatements.P9.SoilTurnover.Proof
