import Mathlib

/-!
# The Standing Ledger: Like-for-Like Cover and Double Entry, with a Lean Proof under the Pinned Toolchain

`EcoLib.Foundations.P29LikeForLikeCover` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `e1e15d3fa135`
- `lean/ViridisStatements/P29/LikeForLikeCover.lean` (SHA-256 `317d16f099d59ab3…`)
- `runs/2026-12-12_P29a49020690968/proofs/P29.LikeForLikeCover.lean` (SHA-256 `9a3e4fd509b943a2…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-12_P29a49020690968/certification.json`
Engine run: 2026-12-12_P29a49020690968
Public since: 2026-12-12

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P29 · The Standing Ledger: cover is like for like, and the books balance

Model: each node of the Standing Ledger has an account with recognised level `w`, latest
reading `x`, baseline `base`, condition class `cls` (higher is better), basin id `basin`,
replacement time `repl` (periods), cover received `cover` and gain assigned out `out`. Its
recognised gain is `w - base`; a reserve of `r` basis points of the gain is held back; the rest,
less what is already assigned, is assignable. Its shortfall is `w - x`, and the part not yet
covered is its open obligation. All subtraction is truncated subtraction on `ℕ`.

A cover attempt `(i, j, amt)` moves `amt` units of node `i`'s assignable gain to node `j`'s open
obligation, and is accepted only if `i` and `j` are in the same basin, `i`'s class is at least
`j`'s, `j` is replaceable within the restoration horizon `H`, and `0 < amt` fits both the
source's assignable gain and the target's open obligation. Otherwise nothing changes.
Self-cover (`i = j`) is ignored.

`Statement` (for all `H` and `r`, a conjunction of five parts):
1. pair conservation: the units leaving the source equal the units arriving at the target;
2. no overspend and no over-cover: one attempt never pushes `out` above the gain net of
   reserve, nor `cover` above the shortfall, if they were not above before;
3. like for like over any history: a node whose every other node is of a lower class or in
   another basin keeps exactly the cover it had;
4. irreversibles over any history: a node with `H < repl` keeps exactly the cover it had;
5. double entry: over any sequence of attempts among the first `n` nodes, total `out` and
   total `cover` change by the same amount (stated additively, without subtraction).

Classes, basins, replacement times and readings are inputs the statement does not check.
"Like for like" means only "same basin and no lower class", a coarse stand-in for ecological
equivalence. The statement certifies the bookkeeping, not any site, any reading, or any
arrangement in which cover carries money. Rule and core-only proof: viridis-eco-funding
(`proofs/StandingLedger.lean`, Hart 2026, working paper).
-/

namespace ViridisStatements.P29.LikeForLikeCover

/-- A node's ledger account. -/
structure Acct where
  w : ℕ
  x : ℕ
  base : ℕ
  cls : ℕ
  basin : ℕ
  repl : ℕ
  cover : ℕ
  out : ℕ

/-- Recognised gain above baseline (truncated). -/
def gain (a : Acct) : ℕ := a.w - a.base

/-- Reserve held back: `r` basis points of the gain, rounded down. -/
def reserve (r : ℕ) (a : Acct) : ℕ := gain a * r / 10000

/-- Gain still free to assign as cover (truncated). -/
def assignable (r : ℕ) (a : Acct) : ℕ := gain a - reserve r a - a.out

/-- Standing complexity below the recognised level (truncated). -/
def shortfall (a : Acct) : ℕ := a.w - a.x

/-- Shortfall not yet covered (truncated). -/
def openOb (a : Acct) : ℕ := shortfall a - a.cover

/-- When may `amt` units of `s`'s gain cover `d`'s shortfall? -/
def coverOK (H r : ℕ) (s d : Acct) (amt : ℕ) : Prop :=
  s.basin = d.basin ∧ d.cls ≤ s.cls ∧ d.repl ≤ H ∧ 0 < amt ∧
    amt ≤ assignable r s ∧ amt ≤ openOb d

instance (H r : ℕ) (s d : Acct) (amt : ℕ) : Decidable (coverOK H r s d amt) := by
  unfold coverOK; infer_instance

/-- Apply one cover between a source and a target account, or change nothing. -/
def applyCover (H r : ℕ) (s d : Acct) (amt : ℕ) : Acct × Acct :=
  if coverOK H r s d amt then ({ s with out := s.out + amt }, { d with cover := d.cover + amt })
  else (s, d)

/-- A ledger is a total map from node index to account. -/
abbrev Ledger := ℕ → Acct

/-- Replace account `i`. -/
def upd (L : Ledger) (i : ℕ) (a : Acct) : Ledger := fun k => if k = i then a else L k

/-- One cover attempt `(source, target, amount)`. Self-cover is ignored. -/
def attempt (H r : ℕ) (L : Ledger) (t : ℕ × ℕ × ℕ) : Ledger :=
  if t.1 = t.2.1 then L
  else
    let p := applyCover H r (L t.1) (L t.2.1) t.2.2
    upd (upd L t.1 p.1) t.2.1 p.2

/-- A sequence of cover attempts, applied in order. -/
def attempts (H r : ℕ) (L : Ledger) (ts : List (ℕ × ℕ × ℕ)) : Ledger :=
  ts.foldl (attempt H r) L

/-- Total gain assigned out by nodes `0, …, n - 1`. -/
def sumOut (L : Ledger) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (L k).out

/-- Total cover applied to nodes `0, …, n - 1`. -/
def sumCover (L : Ledger) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (L k).cover

/-- **Proposed sealed target `P29.LikeForLikeCover`.** -/
def Statement : Prop :=
  ∀ H r : ℕ,
    -- 1. pair conservation
    (∀ (s d : Acct) (amt : ℕ),
      (applyCover H r s d amt).1.out + d.cover = s.out + (applyCover H r s d amt).2.cover) ∧
    -- 2. no overspend and no over-cover
    (∀ (s d : Acct) (amt : ℕ),
      (s.out ≤ gain s - reserve r s → (applyCover H r s d amt).1.out ≤ gain s - reserve r s) ∧
      (d.cover ≤ shortfall d → (applyCover H r s d amt).2.cover ≤ shortfall d)) ∧
    -- 3. like for like, over any history
    (∀ (ts : List (ℕ × ℕ × ℕ)) (L : Ledger) (j : ℕ),
      (∀ i, i ≠ j → (L i).cls < (L j).cls ∨ (L i).basin ≠ (L j).basin) →
        (attempts H r L ts j).cover = (L j).cover) ∧
    -- 4. irreversibles, over any history
    (∀ (ts : List (ℕ × ℕ × ℕ)) (L : Ledger) (j : ℕ),
      H < (L j).repl → (attempts H r L ts j).cover = (L j).cover) ∧
    -- 5. double entry over the first `n` nodes
    (∀ (n : ℕ) (ts : List (ℕ × ℕ × ℕ)) (L : Ledger),
      (∀ t ∈ ts, t.1 < n ∧ t.2.1 < n) →
        sumOut (attempts H r L ts) n + sumCover L n = sumOut L n + sumCover (attempts H r L ts) n)

/-! ## Sanity checks

Accounts are written `(w, x, base, cls, basin, repl)` with `cover = out = 0`; each check reports
`(source.out, target.cover)` after one attempt with horizon `H = 50` and reserve `r = 1000`
basis points (10%), so a source with gain 100 has assignable gain 90. -/

/-- An account with nothing assigned and nothing covered. -/
def acct (w x base cls basin repl : ℕ) : Acct :=
  { w := w, x := x, base := base, cls := cls, basin := basin, repl := repl, cover := 0, out := 0 }

/-- Accepted: same class, same basin, replaceable, `40` within both limits. -/
example : (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 100 60 100 3 1 10) 40).1.out = 40 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 100 60 100 3 1 10) 40).2.cover = 40 := by
  decide

/-- Refused: a class-2 source cannot cover a class-5 target. -/
example : (applyCover 50 1000 (acct 200 200 100 2 1 10) (acct 100 60 100 5 1 10) 40).1.out = 0 ∧
    (applyCover 50 1000 (acct 200 200 100 2 1 10) (acct 100 60 100 5 1 10) 40).2.cover = 0 := by
  decide

/-- Refused: the source is in another basin. -/
example : (applyCover 50 1000 (acct 200 200 100 3 2 10) (acct 100 60 100 3 1 10) 40).1.out = 0 ∧
    (applyCover 50 1000 (acct 200 200 100 3 2 10) (acct 100 60 100 3 1 10) 40).2.cover = 0 := by
  decide

/-- Refused: the target's replacement time `300` exceeds the horizon `50`. -/
example : (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 100 60 100 3 1 300) 40).1.out = 0 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 100 60 100 3 1 300) 40).2.cover = 0 := by
  decide

/-- Refused: `91` exceeds the assignable gain `90` (the target's open obligation is `200`). -/
example : assignable 1000 (acct 200 200 100 3 1 10) = 90 ∧
    openOb (acct 300 100 100 3 1 10) = 200 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 300 100 100 3 1 10) 91).1.out = 0 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 300 100 100 3 1 10) 91).2.cover = 0 := by
  decide

/-- Refused: `41` exceeds the open obligation `40`. -/
example : openOb (acct 100 60 100 3 1 10) = 40 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 100 60 100 3 1 10) 41).1.out = 0 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10) (acct 100 60 100 3 1 10) 41).2.cover = 0 := by
  decide

/-- Negative control for part 3: in a two-node ledger where node 0 has the same class and basin
as node 1 (so part 3's hypothesis fails for `j = 1`), one attempt changes node 1's cover from
`0` to `40`; the totals still balance (part 5 with `n = 2`). -/
example :
    (attempts 50 1000 (fun k => if k = 0 then acct 200 200 100 3 1 10 else acct 100 60 100 3 1 10)
      [(0, 1, 40)] 1).cover = 40 ∧
    sumOut (attempts 50 1000
      (fun k => if k = 0 then acct 200 200 100 3 1 10 else acct 100 60 100 3 1 10)
      [(0, 1, 40)]) 2 = 40 ∧
    sumCover (attempts 50 1000
      (fun k => if k = 0 then acct 200 200 100 3 1 10 else acct 100 60 100 3 1 10)
      [(0, 1, 40)]) 2 = 40 := by
  decide

/-- Self-cover is ignored. -/
example :
    (attempts 50 1000 (fun _ => acct 200 60 100 3 1 10) [(0, 0, 40)] 0).cover = 0 := by
  decide

end ViridisStatements.P29.LikeForLikeCover


namespace ViridisStatements.P29.LikeForLikeCover.Proof

open ViridisStatements.P29.LikeForLikeCover

/-- Pair conservation for one cover between two accounts. -/
theorem pair_conservation (H r : ℕ) (s d : Acct) (amt : ℕ) :
    (applyCover H r s d amt).1.out + d.cover = s.out + (applyCover H r s d amt).2.cover := by
  unfold applyCover
  split_ifs <;> simp <;> omega

/-- A cover never pushes the source's `out` past its gain net of reserve. -/
theorem no_overspend (H r : ℕ) (s d : Acct) (amt : ℕ)
    (h : s.out ≤ gain s - reserve r s) :
    (applyCover H r s d amt).1.out ≤ gain s - reserve r s := by
  unfold applyCover
  split_ifs with hc
  · obtain ⟨-, -, -, -, ha, -⟩ := hc
    simp only [assignable] at ha
    simp only
    omega
  · exact h

/-- A cover never pushes the target's `cover` past its shortfall. -/
theorem no_overcover (H r : ℕ) (s d : Acct) (amt : ℕ)
    (h : d.cover ≤ shortfall d) :
    (applyCover H r s d amt).2.cover ≤ shortfall d := by
  unfold applyCover
  split_ifs with hc
  · obtain ⟨-, -, -, -, -, hb⟩ := hc
    simp only [openOb] at hb
    simp only
    omega
  · exact h

/-- The static fields of every node survive one attempt. -/
theorem attempt_static (H r : ℕ) (L : Ledger) (t : ℕ × ℕ × ℕ) (k : ℕ) :
    (attempt H r L t k).cls = (L k).cls ∧ (attempt H r L t k).basin = (L k).basin ∧
      (attempt H r L t k).repl = (L k).repl := by
  unfold attempt
  split_ifs with h0
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [upd, applyCover]
    by_cases hk2 : k = t.2.1
    · subst hk2
      split_ifs <;> simp_all
    · by_cases hk1 : k = t.1
      · subst hk1
        split_ifs <;> simp_all
      · simp [hk1, hk2]

/-- If one attempt changes node `j`'s cover, then `j` was the target of an accepted cover
from a different node. -/
theorem attempt_cover (H r : ℕ) (L : Ledger) (t : ℕ × ℕ × ℕ) (j : ℕ)
    (hch : (attempt H r L t j).cover ≠ (L j).cover) :
    t.2.1 = j ∧ t.1 ≠ j ∧ coverOK H r (L t.1) (L j) t.2.2 := by
  unfold attempt at hch
  split_ifs at hch with h0
  · exact absurd rfl hch
  · by_cases hj : j = t.2.1
    · subst hj
      refine ⟨rfl, h0, ?_⟩
      by_contra hc
      apply hch
      simp [upd, applyCover, hc, h0]
    · exfalso
      apply hch
      by_cases hj1 : j = t.1
      · subst hj1
        simp only [upd, applyCover, if_neg hj, if_pos rfl]
        split_ifs <;> rfl
      · simp [upd, hj, hj1]

theorem like_for_like (H r : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (L : Ledger) (j : ℕ),
      (∀ i, i ≠ j → (L i).cls < (L j).cls ∨ (L i).basin ≠ (L j).basin) →
        (attempts H r L ts j).cover = (L j).cover := by
  induction ts with
  | nil => intro L j _; rfl
  | cons t ts ih =>
    intro L j hL
    have hL' : ∀ i, i ≠ j → (attempt H r L t i).cls < (attempt H r L t j).cls ∨
        (attempt H r L t i).basin ≠ (attempt H r L t j).basin := by
      intro i hi
      rw [(attempt_static H r L t i).1, (attempt_static H r L t i).2.1,
        (attempt_static H r L t j).1, (attempt_static H r L t j).2.1]
      exact hL i hi
    have h1 := ih (attempt H r L t) j hL'
    show (attempts H r (attempt H r L t) ts j).cover = (L j).cover
    rw [h1]
    by_contra hne
    obtain ⟨-, hij, hc⟩ := attempt_cover H r L t j hne
    obtain ⟨hb, hcl, -⟩ := hc
    rcases hL t.1 hij with h | h
    · omega
    · exact h hb

theorem irreversible (H r : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (L : Ledger) (j : ℕ), H < (L j).repl → (attempts H r L ts j).cover = (L j).cover := by
  induction ts with
  | nil => intro L j _; rfl
  | cons t ts ih =>
    intro L j hL
    have hL' : H < (attempt H r L t j).repl := by
      rw [(attempt_static H r L t j).2.2]; exact hL
    have h1 := ih (attempt H r L t) j hL'
    show (attempts H r (attempt H r L t) ts j).cover = (L j).cover
    rw [h1]
    by_contra hne
    obtain ⟨-, -, hc⟩ := attempt_cover H r L t j hne
    obtain ⟨-, -, hrep, -⟩ := hc
    omega

/-- Replacing one account inside the range shifts any additive total by the difference. -/
theorem sum_upd (f : Acct → ℕ) (L : Ledger) (i : ℕ) (a : Acct) (n : ℕ) (hi : i < n) :
    (∑ k ∈ Finset.range n, f (upd L i a k)) + f (L i) =
      (∑ k ∈ Finset.range n, f (L k)) + f a := by
  have hm : i ∈ Finset.range n := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ (fun k => f (L k)) hm]
  have hrest : (∑ k ∈ (Finset.range n).erase i, f (upd L i a k)) =
      ∑ k ∈ (Finset.range n).erase i, f (L k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have : k ≠ i := Finset.ne_of_mem_erase hk
    simp [upd, this]
  rw [hrest]
  simp only [upd, if_true]
  omega

theorem attempt_double_entry (H r : ℕ) (L : Ledger) (t : ℕ × ℕ × ℕ) (n : ℕ)
    (h1 : t.1 < n) (h2 : t.2.1 < n) :
    sumOut (attempt H r L t) n + sumCover L n = sumOut L n + sumCover (attempt H r L t) n := by
  unfold attempt
  split_ifs with h0
  · rfl
  · simp only [sumOut, sumCover]
    set p := applyCover H r (L t.1) (L t.2.1) t.2.2 with hp
    have hpc := pair_conservation H r (L t.1) (L t.2.1) t.2.2
    rw [← hp] at hpc
    have hp1c : p.1.cover = (L t.1).cover := by
      rw [hp]; unfold applyCover; split_ifs <;> rfl
    have hp2o : p.2.out = (L t.2.1).out := by
      rw [hp]; unfold applyCover; split_ifs <;> rfl
    have hd : upd L t.1 p.1 t.2.1 = L t.2.1 := by
      simp [upd, Ne.symm h0]
    have o2 := sum_upd (fun a => a.out) (upd L t.1 p.1) t.2.1 p.2 n h2
    have o1 := sum_upd (fun a => a.out) L t.1 p.1 n h1
    have c2 := sum_upd (fun a => a.cover) (upd L t.1 p.1) t.2.1 p.2 n h2
    have c1 := sum_upd (fun a => a.cover) L t.1 p.1 n h1
    simp only [hd] at o2 c2
    dsimp only at o1 o2 c1 c2
    omega

theorem double_entry (H r n : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (L : Ledger), (∀ t ∈ ts, t.1 < n ∧ t.2.1 < n) →
      sumOut (attempts H r L ts) n + sumCover L n = sumOut L n + sumCover (attempts H r L ts) n := by
  induction ts with
  | nil => intro L _; rfl
  | cons t ts ih =>
    intro L hts
    have ht := hts t List.mem_cons_self
    have hrest : ∀ u ∈ ts, u.1 < n ∧ u.2.1 < n := fun u hu => hts u (List.mem_cons_of_mem _ hu)
    have hA := ih (attempt H r L t) hrest
    have hB := attempt_double_entry H r L t n ht.1 ht.2
    show sumOut (attempts H r (attempt H r L t) ts) n + sumCover L n =
      sumOut L n + sumCover (attempts H r (attempt H r L t) ts) n
    omega

theorem main : ViridisStatements.P29.LikeForLikeCover.Statement := by
  intro H r
  refine ⟨pair_conservation H r, fun s d amt => ⟨no_overspend H r s d amt,
    no_overcover H r s d amt⟩, fun ts L j h => like_for_like H r ts L j h,
    fun ts L j h => irreversible H r ts L j h, fun n ts L h => double_entry H r n ts L h⟩

end ViridisStatements.P29.LikeForLikeCover.Proof
