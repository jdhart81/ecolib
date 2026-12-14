import Mathlib

/-!
# The Standing Ledger: Ratchet, Like-for-Like Cover, Redundancy Bounds, and Kind-Separated Cover

`EcoLib.Foundations.P29KindSeparatedCover` in EcoLib, the Lean library of Viridis's machine-checked results.

Source: `jdhart81/viridis-research` at commit `167949be3614`
- `lean/ViridisStatements/P29/KindSeparatedCover.lean` (SHA-256 `2dff91bf019c1ad8…`)
- `runs/2026-12-13_P29a49127917069/proofs/P29.KindSeparatedCover.lean` (SHA-256 `0b0605d9e2af22e3…`)
Certification: ENGINE_V3_VERIFY, evidence `runs/2026-12-13_P29a49127917069/certification.json`
Engine run: 2026-12-13_P29a49127917069
Public since: 2026-12-13

Lean checks that each proof establishes its stated theorem from its stated hypotheses. It does not check that the hypotheses describe nature: none of these results is field-validated unless its module says so.
Empirical validation: none recorded (not field-validated).
-/

/-!
# P29 · The Standing Ledger: economic gain never covers an ecological shortfall

This module extends the sealed `P29.LikeForLikeCover`. It does not restate that statement's five
parts. The ledger model is the same, with two changes:

* each account carries a `kind` code (`0` ecological, any other code economic);
* a cover is accepted only if, in addition to the like-for-like conditions of
  `P29.LikeForLikeCover`, the kind condition `d.kind ≠ 0 ∨ s.kind = 0` holds. In words, an
  ecological target may be covered only from an ecological source.

The rule is one-directional by design. Ecological gain may still answer for an economic
shortfall under the other conditions. Economic gain may answer for an economic shortfall.
Economic gain never answers for an ecological shortfall.

The definitions copy `P29.LikeForLikeCover` into this namespace. They are self-contained over
Mathlib, so the statement does not depend on the sealed module's `Acct` type. All subtraction is
truncated subtraction on `ℕ`.

`Statement` (for all `H` and `r`, a conjunction of four parts):
1. one attempt: an economic source never changes an ecological target or itself;
2. over any history: an ecological node whose every other node is economic, of a lower class, or
   in another basin keeps exactly the cover it had;
3. kind is fixed: no sequence of attempts changes any node's kind;
4. double entry still holds under the kind rule.

Kinds, classes, basins, replacement times and readings are inputs the statement does not check.
The statement certifies the bookkeeping. It does not certify that any economic reading measures
complexity, or that any economy behaves as the ledger describes. Source rule:
viridis-eco-funding 0.4.0, rule L5 (`proofs/StandingLedger.lean`, Hart 2026, working paper).
-/

namespace ViridisStatements.P29.KindSeparatedCover

/-- A node's ledger account, as in `P29.LikeForLikeCover`, with a kind code
(`0` ecological, any other code economic). -/
structure Acct where
  w : ℕ
  x : ℕ
  base : ℕ
  cls : ℕ
  basin : ℕ
  repl : ℕ
  kind : ℕ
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

/-- When may `amt` units of `s`'s gain cover `d`'s shortfall? The first conjunct is the kind
rule: the target is economic, or the source is ecological. -/
def coverOK (H r : ℕ) (s d : Acct) (amt : ℕ) : Prop :=
  (d.kind ≠ 0 ∨ s.kind = 0) ∧ s.basin = d.basin ∧ d.cls ≤ s.cls ∧ d.repl ≤ H ∧ 0 < amt ∧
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

/-- **Proposed sealed target `P29.KindSeparatedCover`.** -/
def Statement : Prop :=
  ∀ H r : ℕ,
    -- 1. one attempt: economic gain is refused against an ecological shortfall
    (∀ (s d : Acct) (amt : ℕ),
      d.kind = 0 → s.kind ≠ 0 → applyCover H r s d amt = (s, d)) ∧
    -- 2. over any history: an ecological node whose eligible neighbours are all economic
    (∀ (ts : List (ℕ × ℕ × ℕ)) (L : Ledger) (j : ℕ),
      (L j).kind = 0 →
      (∀ i, i ≠ j → (L i).kind ≠ 0 ∨ (L i).cls < (L j).cls ∨ (L i).basin ≠ (L j).basin) →
        (attempts H r L ts j).cover = (L j).cover) ∧
    -- 3. kind is fixed
    (∀ (ts : List (ℕ × ℕ × ℕ)) (L : Ledger) (k : ℕ),
      (attempts H r L ts k).kind = (L k).kind) ∧
    -- 4. double entry over the first `n` nodes still holds
    (∀ (n : ℕ) (ts : List (ℕ × ℕ × ℕ)) (L : Ledger),
      (∀ t ∈ ts, t.1 < n ∧ t.2.1 < n) →
        sumOut (attempts H r L ts) n + sumCover L n = sumOut L n + sumCover (attempts H r L ts) n)

/-! ## Sanity checks

Accounts are written `(w, x, base, cls, basin, repl, kind)` with `cover = out = 0`. Each check
reports `(source.out, target.cover)` after one attempt with horizon `H = 50` and reserve
`r = 1000` basis points (10%). -/

/-- An account with nothing assigned and nothing covered. -/
def acct (w x base cls basin repl kind : ℕ) : Acct :=
  { w := w, x := x, base := base, cls := cls, basin := basin, repl := repl, kind := kind,
    cover := 0, out := 0 }

/-- Accepted: ecological gain covers an ecological shortfall (same class and basin). -/
example :
    (applyCover 50 1000 (acct 200 200 100 3 1 10 0) (acct 100 60 100 3 1 10 0) 40).1.out = 40 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10 0) (acct 100 60 100 3 1 10 0) 40).2.cover = 40 := by
  decide

/-- Refused: economic gain of a higher class against an ecological shortfall. -/
example :
    (applyCover 50 1000 (acct 200 200 100 5 1 10 1) (acct 100 60 100 3 1 10 0) 40).1.out = 0 ∧
    (applyCover 50 1000 (acct 200 200 100 5 1 10 1) (acct 100 60 100 3 1 10 0) 40).2.cover = 0 := by
  decide

/-- Accepted (one-directional rule): ecological gain answers for an economic shortfall. This is
also the negative control for part 1: here the source is ecological and the target economic, so
part 1's hypothesis fails, and the attempt changes both accounts. -/
example :
    (applyCover 50 1000 (acct 200 200 100 3 1 10 0) (acct 100 60 100 3 1 10 1) 40).1.out = 40 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10 0) (acct 100 60 100 3 1 10 1) 40).2.cover = 40 := by
  decide

/-- Accepted: economic gain covers an economic shortfall. -/
example :
    (applyCover 50 1000 (acct 200 200 100 3 1 10 1) (acct 100 60 100 3 1 10 1) 40).1.out = 40 ∧
    (applyCover 50 1000 (acct 200 200 100 3 1 10 1) (acct 100 60 100 3 1 10 1) 40).2.cover = 40 := by
  decide

/-- The kind code is not just `1`: any nonzero code (here `7`) is economic and is refused against
an ecological target. -/
example :
    (applyCover 50 1000 (acct 200 200 100 5 1 10 7) (acct 100 60 100 3 1 10 0) 40).2.cover = 0 := by
  decide

/-- Over a history (part 2 with `j = 1`): node 0 is economic, node 2 is ecological but in another
basin. No attempt into node 1 is accepted, while the economic node 0 still receives ecological
cover from node 1 (the rule is one-directional). Kinds stay as they were (part 3), and the totals
balance (part 4 with `n = 3`). -/
example :
    let L : Ledger := fun k =>
      if k = 0 then acct 200 60 100 3 1 10 1
      else if k = 1 then acct 200 60 100 3 1 10 0
      else acct 200 60 100 9 2 10 0
    let ts : List (ℕ × ℕ × ℕ) := [(0, 1, 40), (2, 1, 40), (1, 0, 30)]
    (attempts 50 1000 L ts 1).cover = 0 ∧
    (attempts 50 1000 L ts 0).cover = 30 ∧
    (attempts 50 1000 L ts 0).kind = 1 ∧ (attempts 50 1000 L ts 1).kind = 0 ∧
    sumOut (attempts 50 1000 L ts) 3 = 30 ∧ sumCover (attempts 50 1000 L ts) 3 = 30 := by
  decide

/-- Negative control for part 2: if node 0 is ecological rather than economic (part 2's
hypothesis fails for `j = 1`), the same first attempt is accepted and node 1's cover rises from
`0` to `40`. -/
example :
    (attempts 50 1000
      (fun k => if k = 0 then acct 200 60 100 5 1 10 0 else acct 200 60 100 3 1 10 0)
      [(0, 1, 40)] 1).cover = 40 := by
  decide

end ViridisStatements.P29.KindSeparatedCover


namespace ViridisStatements.P29.KindSeparatedCover.Proof

open ViridisStatements.P29.KindSeparatedCover

/-- Part 1: an economic source never changes an ecological target or itself. -/
theorem econ_refused (H r : ℕ) (s d : Acct) (amt : ℕ) (hd : d.kind = 0) (hs : s.kind ≠ 0) :
    applyCover H r s d amt = (s, d) := by
  unfold applyCover
  rw [if_neg]
  rintro ⟨hk, -⟩
  rcases hk with h | h
  · exact h hd
  · exact hs h

/-- The static fields of every node survive one attempt. -/
theorem attempt_static (H r : ℕ) (L : Ledger) (t : ℕ × ℕ × ℕ) (k : ℕ) :
    (attempt H r L t k).kind = (L k).kind ∧ (attempt H r L t k).cls = (L k).cls ∧
      (attempt H r L t k).basin = (L k).basin := by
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

/-- Part 3: kind is fixed over any history. -/
theorem kind_fixed (H r : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (L : Ledger) (k : ℕ), (attempts H r L ts k).kind = (L k).kind := by
  induction ts with
  | nil => intro L k; rfl
  | cons t ts ih =>
    intro L k
    show (attempts H r (attempt H r L t) ts k).kind = (L k).kind
    rw [ih (attempt H r L t) k, (attempt_static H r L t k).1]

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

/-- Part 2: an ecological node whose other nodes are all economic, of a lower class, or in
another basin keeps its cover over any history. -/
theorem eco_isolated (H r : ℕ) (ts : List (ℕ × ℕ × ℕ)) :
    ∀ (L : Ledger) (j : ℕ), (L j).kind = 0 →
      (∀ i, i ≠ j → (L i).kind ≠ 0 ∨ (L i).cls < (L j).cls ∨ (L i).basin ≠ (L j).basin) →
        (attempts H r L ts j).cover = (L j).cover := by
  induction ts with
  | nil => intro L j _ _; rfl
  | cons t ts ih =>
    intro L j hj hL
    have hj' : (attempt H r L t j).kind = 0 := by
      rw [(attempt_static H r L t j).1]; exact hj
    have hL' : ∀ i, i ≠ j → (attempt H r L t i).kind ≠ 0 ∨
        (attempt H r L t i).cls < (attempt H r L t j).cls ∨
        (attempt H r L t i).basin ≠ (attempt H r L t j).basin := by
      intro i hi
      rw [(attempt_static H r L t i).1, (attempt_static H r L t i).2.1,
        (attempt_static H r L t i).2.2, (attempt_static H r L t j).2.1,
        (attempt_static H r L t j).2.2]
      exact hL i hi
    have h1 := ih (attempt H r L t) j hj' hL'
    show (attempts H r (attempt H r L t) ts j).cover = (L j).cover
    rw [h1]
    by_contra hne
    obtain ⟨-, hij, hc⟩ := attempt_cover H r L t j hne
    obtain ⟨hk, hb, hcl, -⟩ := hc
    rcases hL t.1 hij with h | h | h
    · rcases hk with hk | hk
      · exact hk hj
      · exact h hk
    · omega
    · exact h hb

/-- Pair conservation for one cover between two accounts. -/
theorem pair_conservation (H r : ℕ) (s d : Acct) (amt : ℕ) :
    (applyCover H r s d amt).1.out + d.cover = s.out + (applyCover H r s d amt).2.cover := by
  unfold applyCover
  split_ifs <;> simp <;> omega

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

/-- Part 4: double entry over the first `n` nodes. -/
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

theorem main : ViridisStatements.P29.KindSeparatedCover.Statement := by
  intro H r
  refine ⟨fun s d amt hd hs => econ_refused H r s d amt hd hs,
    fun ts L j hj h => eco_isolated H r ts L j hj h,
    fun ts L k => kind_fixed H r ts L k,
    fun n ts L h => double_entry H r n ts L h⟩

end ViridisStatements.P29.KindSeparatedCover.Proof
