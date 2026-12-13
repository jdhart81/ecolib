import Mathlib

/-!
# The Standing Ledger: A Lean Proof of the Persistence Ratchet

`EcoLib.Foundations.P29StandingRatchet` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `e1e15d3fa135`
- `lean/ViridisStatements/P29/StandingRatchet.lean` (SHA-256 `22fa411f3e75fc11…`)
- `runs/2026-12-12_P29a49020653945/proofs/P29.StandingRatchet.lean` (SHA-256 `4d659c54901ae69c…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-12_P29a49020653945/certification.json`
Engine run: 2026-12-12_P29a49020653945
Public since: 2026-12-12

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P29 · The Standing Ledger: only gain that persists is recognised

Model: one node of the Standing Ledger (a woodland, a wetland, a farm) is read once per period.
It keeps a high-water mark `h`, a recognised level `w`, its latest effective reading `x` and a
window `win` of its last `V + 1` effective readings, newest first. A period with no reading
(`none`) counts as a reading of `min x w`, so a missing period never shows a level above the
recognised one. With a ceiling `cap = some c`, a reading is clipped to `h + c`. The recognised
level rises to the window minimum only when the window is full (`V + 1` readings, spanning `V`
periods).

`Statement` (a conjunction of five parts):
1. bounds: after any history from baseline `b`, `b ≤ w ≤ h`;
2. no gain below the baseline: if no reading exceeds `b`, then `w = b` and `h = b`, whatever
   the path (drawing a node down and restoring it earns nothing);
3. persistence: if one period raises `w`, the new window is full and every reading in it is at
   or above the new `w`;
4. completeness: whenever the window is full, its minimum is recognised (`listMin win ≤ w`);
5. ceiling: with a ceiling `c` per period, `h ≤ b + t * c` after `t` periods.

All quantities are natural numbers (whole complexity units). Readings, baselines, `V` and the
ceiling are inputs the statement takes as given and does not check. The statement is about the
recursion only: it makes no claim that any reading is true, about any ecosystem, or about any
measure of complexity. The rule and a core-only proof are from viridis-eco-funding
(`proofs/StandingLedger.lean`, Hart 2026, working paper).
-/

namespace ViridisStatements.P29.StandingRatchet

/-- State of one node: high-water mark `h`, recognised level `w`, latest effective reading `x`,
and the window `win` of the most recent effective readings, newest first. -/
structure Node where
  h : ℕ
  w : ℕ
  x : ℕ
  win : List ℕ

/-- Minimum of a list; `0` for the empty list (a window is never empty after a step). -/
def listMin : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: b :: t => min a (listMin (b :: t))

/-- A node starts at its baseline `b`, which is recognised from the outset. -/
def init (b : ℕ) : Node := { h := b, w := b, x := b, win := [b] }

/-- Effective reading. With no reading, `min x w` (nothing above the recognised level counts as
observed); a reading `v` is clipped to `h + c` under a ceiling `some c`. -/
def effReading (n : Node) (cap r : Option ℕ) : ℕ :=
  match r, cap with
  | none, _ => min n.x n.w
  | some v, none => v
  | some v, some c => min v (n.h + c)

/-- One period. `V` is the number of periods a level must persist before it is recognised. -/
def step (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) : Node :=
  let x' := effReading n cap r
  let win' := (x' :: n.win).take (V + 1)
  { h := max n.h x'
    w := if win'.length = V + 1 then max n.w (listMin win') else n.w
    x := x'
    win := win' }

/-- A whole history of readings (oldest first) from baseline `b`. -/
def run (V : ℕ) (cap : Option ℕ) (b : ℕ) (rs : List (Option ℕ)) : Node :=
  rs.foldl (step V cap) (init b)

/-- **Proposed sealed target `P29.StandingRatchet`.** -/
def Statement : Prop :=
  -- 1. bounds: the baseline stays recognised and `w` never exceeds the high-water mark
  (∀ (V : ℕ) (cap : Option ℕ) (b : ℕ) (rs : List (Option ℕ)),
    b ≤ (run V cap b rs).w ∧ (run V cap b rs).w ≤ (run V cap b rs).h) ∧
  -- 2. no gain below the baseline: degrade-then-restore earns nothing
  (∀ (V : ℕ) (cap : Option ℕ) (b : ℕ) (rs : List (Option ℕ)),
    (∀ v : ℕ, some v ∈ rs → v ≤ b) →
      (run V cap b rs).w = b ∧ (run V cap b rs).h = b) ∧
  -- 3. persistence: a rise in `w` needs a full window standing at or above the new level
  (∀ (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ),
    n.w < (step V cap n r).w →
      (step V cap n r).win.length = V + 1 ∧ ∀ y ∈ (step V cap n r).win, (step V cap n r).w ≤ y) ∧
  -- 4. completeness: a full window's minimum is always recognised
  (∀ (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ),
    (step V cap n r).win.length = V + 1 → listMin (step V cap n r).win ≤ (step V cap n r).w) ∧
  -- 5. ceiling: with at most `c` gain per period, `h ≤ b + t * c` after `t` periods
  (∀ (V c b : ℕ) (rs : List (Option ℕ)),
    (run V (some c) b rs).h ≤ b + rs.length * c)

/-! ## Sanity checks (as `(h, w, x)` of the run) -/

/-- Steady growth, `V = 2`: gain is recognised once it has persisted. -/
example : (run 2 none 100 [some 110, some 120, some 130, some 130, some 130]).h = 130 ∧
    (run 2 none 100 [some 110, some 120, some 130, some 130, some 130]).w = 130 ∧
    (run 2 none 100 [some 110, some 120, some 130, some 130, some 130]).x = 130 := by
  decide

/-- Degrade then restore, `V = 1`: nothing is earned. -/
example : (run 1 none 100 [some 40, some 70, some 100, some 100, some 100]).h = 100 ∧
    (run 1 none 100 [some 40, some 70, some 100, some 100, some 100]).w = 100 ∧
    (run 1 none 100 [some 40, some 70, some 100, some 100, some 100]).x = 100 := by
  decide

/-- A spike that does not persist, `V = 2`: the high-water mark records it, `w` does not. -/
example : (run 2 none 100 [some 150, some 100, some 100, some 100]).h = 150 ∧
    (run 2 none 100 [some 150, some 100, some 100, some 100]).w = 100 ∧
    (run 2 none 100 [some 150, some 100, some 100, some 100]).x = 100 := by
  decide

/-- Ceiling of `10` per period, `V = 1`: readings of `500` are clipped to `h + 10`. -/
example : (run 1 (some 10) 100 [some 500, some 500, some 500]).h = 130 ∧
    (run 1 (some 10) 100 [some 500, some 500, some 500]).w = 120 ∧
    (run 1 (some 10) 100 [some 500, some 500, some 500]).x = 130 := by
  decide

/-- Missing readings do not vest, `V = 1`. -/
example : (run 1 none 100 [some 120, none, none, some 120, some 120]).h = 120 ∧
    (run 1 none 100 [some 120, none, none, some 120, some 120]).w = 120 ∧
    (run 1 none 100 [some 120, none, none, some 120, some 120]).x = 120 := by
  decide

/-- Missing readings do not vest: after `120, none` with `V = 1` nothing above `100` is yet
recognised, since the empty period reads as `min 120 100 = 100`. -/
example : (run 1 none 100 [some 120, none]).w = 100 ∧ (run 1 none 100 [some 120, none]).x = 100 := by
  decide

/-- Negative control for part 2: without its hypothesis (readings above the baseline), a gain
that persists is recognised, `V = 1`, `b = 100`, readings `120, 120` give `w = 120`. -/
example : (run 1 none 100 [some 120, some 120]).w = 120 ∧ (run 1 none 100 [some 120, some 120]).w ≠ 100 := by
  decide

/-- `listMin` on small lists. -/
example : listMin [] = 0 ∧ listMin [7] = 7 ∧ listMin [5, 3, 9] = 3 := by
  decide

end ViridisStatements.P29.StandingRatchet


namespace ViridisStatements.P29.StandingRatchet.Proof

open ViridisStatements.P29.StandingRatchet

/-- The minimum of a list is at most each of its members. -/
theorem listMin_le_of_mem : ∀ (l : List ℕ) (y : ℕ), y ∈ l → listMin l ≤ y := by
  intro l
  induction l with
  | nil => intro y hy; cases hy
  | cons a t ih =>
    intro y hy
    cases t with
    | nil =>
      simp at hy; subst hy; simp [listMin]
    | cons b t =>
      simp only [listMin]
      rcases List.mem_cons.mp hy with h | h
      · subst h; exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih y h)

/-- The window minimum never exceeds the newest reading. -/
theorem winMin_le_x (V x : ℕ) (l : List ℕ) :
    listMin ((x :: l).take (V + 1)) ≤ x :=
  listMin_le_of_mem _ x (by simp [List.take_succ_cons])

theorem step_h (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) :
    (step V cap n r).h = max n.h (effReading n cap r) := rfl

theorem step_x (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) :
    (step V cap n r).x = effReading n cap r := rfl

theorem step_win (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) :
    (step V cap n r).win = (effReading n cap r :: n.win).take (V + 1) := rfl

theorem step_w (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) :
    (step V cap n r).w =
      if ((effReading n cap r :: n.win).take (V + 1)).length = V + 1 then
        max n.w (listMin ((effReading n cap r :: n.win).take (V + 1))) else n.w := rfl

/-- The recognised level never falls. -/
theorem step_w_mono (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) :
    n.w ≤ (step V cap n r).w := by
  rw [step_w]; split_ifs <;> omega

/-- The recognised level after a step is at most `max w x'`. -/
theorem step_backed (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) :
    (step V cap n r).w ≤ max n.w (effReading n cap r) := by
  have := winMin_le_x V (effReading n cap r) n.win
  rw [step_w]; split_ifs <;> omega

/-- The node invariant `w ≤ h` is preserved by a step. -/
theorem step_ok (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ) (hn : n.w ≤ n.h) :
    (step V cap n r).w ≤ (step V cap n r).h := by
  have := step_backed V cap n r
  rw [step_h]; omega

theorem run_aux (V : ℕ) (cap : Option ℕ) (rs : List (Option ℕ)) :
    ∀ n : Node, n.w ≤ n.h →
      (rs.foldl (step V cap) n).w ≤ (rs.foldl (step V cap) n).h ∧
        n.w ≤ (rs.foldl (step V cap) n).w := by
  induction rs with
  | nil => intro n hn; exact ⟨hn, le_rfl⟩
  | cons r rs ih =>
    intro n hn
    obtain ⟨a, b⟩ := ih (step V cap n r) (step_ok V cap n r hn)
    exact ⟨a, le_trans (step_w_mono V cap n r) b⟩

theorem part1 (V : ℕ) (cap : Option ℕ) (b : ℕ) (rs : List (Option ℕ)) :
    b ≤ (run V cap b rs).w ∧ (run V cap b rs).w ≤ (run V cap b rs).h := by
  obtain ⟨a, c⟩ := run_aux V cap rs (init b) (by simp [init])
  exact ⟨by simpa [init] using c, a⟩

theorem part2 (V : ℕ) (cap : Option ℕ) (b : ℕ) (rs : List (Option ℕ))
    (hrs : ∀ v : ℕ, some v ∈ rs → v ≤ b) :
    (run V cap b rs).w = b ∧ (run V cap b rs).h = b := by
  suffices h : ∀ n : Node, n.w = b → n.h = b → n.x ≤ b →
      (rs.foldl (step V cap) n).w = b ∧ (rs.foldl (step V cap) n).h = b by
    exact h (init b) rfl rfl le_rfl
  induction rs with
  | nil => intro n hw hh _; exact ⟨hw, hh⟩
  | cons r rs ih =>
    intro n hw hh hx
    have hrs' : ∀ v, some v ∈ rs → v ≤ b := fun v hv => hrs v (List.mem_cons_of_mem _ hv)
    have hxe : effReading n cap r ≤ b := by
      cases r with
      | none => simp only [effReading]; omega
      | some v =>
        have hv : v ≤ b := hrs v List.mem_cons_self
        cases cap with
        | none => simpa [effReading] using hv
        | some c => simp only [effReading]; omega
    have hmin := winMin_le_x V (effReading n cap r) n.win
    apply ih hrs' (step V cap n r)
    · rw [step_w]; split_ifs <;> omega
    · rw [step_h]; omega
    · rw [step_x]; exact hxe

theorem part3 (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ)
    (hrise : n.w < (step V cap n r).w) :
    (step V cap n r).win.length = V + 1 ∧ ∀ y ∈ (step V cap n r).win, (step V cap n r).w ≤ y := by
  rw [step_w] at hrise
  split_ifs at hrise with hlen
  · refine ⟨by rw [step_win]; exact hlen, ?_⟩
    intro y hy
    rw [step_win] at hy
    rw [step_w, if_pos hlen]
    have := listMin_le_of_mem _ y hy
    omega
  · omega

theorem part4 (V : ℕ) (cap : Option ℕ) (n : Node) (r : Option ℕ)
    (hlen : (step V cap n r).win.length = V + 1) :
    listMin (step V cap n r).win ≤ (step V cap n r).w := by
  rw [step_win] at hlen ⊢
  rw [step_w, if_pos hlen]
  exact le_max_right _ _

theorem step_ceiling (V c : ℕ) (n : Node) (r : Option ℕ) (hn : n.w ≤ n.h) :
    (step V (some c) n r).h ≤ n.h + c := by
  rw [step_h]
  cases r with
  | none => simp only [effReading]; omega
  | some v => simp only [effReading]; omega

theorem part5 (V c b : ℕ) (rs : List (Option ℕ)) :
    (run V (some c) b rs).h ≤ b + rs.length * c := by
  suffices h : ∀ n : Node, n.w ≤ n.h →
      (rs.foldl (step V (some c)) n).h ≤ n.h + rs.length * c by
    simpa [init, run] using h (init b) (by simp [init])
  induction rs with
  | nil => intro n _; simp
  | cons r rs ih =>
    intro n hn
    have h2 := step_ceiling V c n r hn
    have h3 := ih (step V (some c) n r) (step_ok V (some c) n r hn)
    simp only [List.foldl, List.length_cons]
    have : (rs.length + 1) * c = rs.length * c + c := by rw [Nat.add_mul, one_mul]
    omega

theorem main : ViridisStatements.P29.StandingRatchet.Statement :=
  ⟨part1, part2, part3, part4, part5⟩

end ViridisStatements.P29.StandingRatchet.Proof
