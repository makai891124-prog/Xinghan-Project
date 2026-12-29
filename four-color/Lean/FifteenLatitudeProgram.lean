import FifteenLatitudeMinimum

/-!
高度 k+1 时的路线用首列与随后的 k 个二选一记录表示。两个额外的位负责首圈状态。这里不把越过末圈以后不再使用的记录当成不同路线。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

abbrev Program (n k : Nat) := Fin n × (Fin k → Bool) × Color

def slide (j : Fin n) (b : Bool) := if b then previous j else j

def run (x : Fin n) (cmd : Fin k → Bool) : Nat → Fin n
  | 0 => x
  | l+1 => if h : l<k then slide (run x cmd l) (cmd ⟨l,h⟩) else x

theorem slides (i : Fin n) (b : Bool) : slope i (slide i b) := by
  cases b
  · exact .inl rfl
  exact .inr (next_prev i).symm

theorem line (x : Fin n) (cmd : Fin k → Bool) :
    Path (run x cmd) (k+1) := by
  intro l z
  rw [run.eq_2,dite_eq_left (by omega : l<k)]
  exact slides _ _

theorem moves_read (h : 2≤n) (i : Fin n) (b : Bool) :
    decide (slide i b ≠ i) = b := by
  cases b <;> simp [slide,moves_back h]

def commands (k : Nat) (c : Nat → Fin n) (i : Fin k) :=
  decide (c (i.val+1) ≠ c i.val)

theorem cmd_back (h : 2≤n) (i : Fin n) (cmd : Fin k → Bool) :
    commands k (run i cmd) = cmd := by
  funext r
  rw [commands,run.eq_2,dite_eq_left r.isLt,moves_read h]

theorem rebuild (z : Path c (k+1)) {i : Nat} (t : i≤k) :
    run (c 0) (commands k c) i = c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,dite_eq_left (by omega : i<k),ih (by omega),slide,commands]
    simp only [decide_eq_true_eq]
    rcases (next_slope ..).mp (z i (by omega)) with e|e
    · rw [ite_eq_right (not_not_intro e)]; exact e.symm
    split
    · exact e.symm
    exact (Classical.byContradiction fun u =>
      (by assumption : ¬c (i+1) ≠ c i) (Ne.symm u))

theorem same_first {d : Nat → Fin n} (u : ∀ i, i<k → c i=d i) :
    changed (k:=k) c=changed d := by
  funext a
  cases a with
  | north | south => rfl
  | ring r i => rw [changed,changed,u _ r.isLt]

theorem unique_first {d : Nat → Fin n} (u : changed (k:=k) c=changed d) :
    ∀ i, i<k → c i=d i := by
  intro i e
  have t : base i (c i) (c i) = base i (d i) (c i) := congrFun u (.ring ⟨i,e⟩ (c i))
  apply Classical.byContradiction
  intro m
  simp [base,m] at t

end Xinghan.Marked.Latitude
