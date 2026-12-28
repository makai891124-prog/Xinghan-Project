import FifteenSpanLayers

/-!
对核心三个接触面的限制只需看一份固定边表。给定任意半径，同时在每一行的计数、任一三边开口、全部可见短距离和过切口的同面读数上保持一致。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

def exit (i : Fin n) (p : P) : Edge n :=
  next i (match p with | .z => 2 | .a => 3 | .b => 6)

theorem forward (i j₀ : Fin n) (h : j₀.val=i.val+1) (p : P) :
    entryAt j₀ p = exit i p := by
  unfold entryAt exit
  split
  · omega
  congr 1
  exact Fin.ext (by simp;omega)

theorem initial (i : Fin n) (h : i.val=0) (p : P) :
    entryAt i p = central (match p with | .z => 4 | .a => 0 | .b => 8) := by
  cases p <;> simp [entryAt,h]

def rim : List Core :=
  [4,15,12,8] ++ [4,0,2,3,1] ++ [0,8,5,7,6]

def Outer : Edge n → Edge n → Prop
  | central a,next _ _ => a ∈ rim
  | next _ _,central a => a ∈ rim
  | _,_ => True

theorem quiet_core (e : Core) (m : e ∈ rim) : affected e = false := by
  revert e
  decide

/-- Faces crossing the first cut must enter through a face incident to
    the removed central star. The estimate permits the entire other side. -/
theorem same_face (w v : Word n) (e f : Edge n) (h : Outer e f) :
    table w e f = table v e f := by
  have onRim (a : Core) (i : Fin n) (t : Slot) (m : a ∈ rim) :
      table w (central a) (next i t) = table v (central a) (next i t) := by
    have u := cross w v a i t
    rw [quiet_core a m,Bool.and_false,Bool.false_and] at u
    exact beq_iff_eq.mp (by simpa using u)
  cases e with
  | central a =>
    cases f with
    | central b => rfl
    | next i t => exact onRim a i t h
  | next i t =>
    cases f with
    | central a =>
      rw [symm,symm v];exact onRim a i t h
    | next j₀ k => rw [internal,internal]

theorem invisible_change (r : Nat) :
    ∃ w v : Word (r+1),
    SingleSame (table w) (table v) ∧
    (∀ e, totals (table w e) = totals (table v e)) ∧
    (∀ e f, Outer e f ∨ Near r e f → table w e f = table v e f) ∧
    reading w (central 18) (central 18)=1 ∧ reading v (central 18) (central 18)=1 ∧
    table w (central 18) (next (Fin.last r) 4)=false ∧
    table v (central 18) (next (Fin.last r) 4)=true := by
  let w : Word (r+1) := fun _ => false
  let v : Word (r+1) := fun i => decide (i.val=r)
  have f : Prefix w v r := by
    intro i m
    simp [w,v,show i.val≠r by omega]
  refine ⟨w,v,invisible w v,row_counts w v,?_,certificate w,certificate v,
    retrieve w _,?_⟩
  · intro e b h
    exact h.elim (same_face w v e b) (nearby f)
  rw [retrieve]
  simp [v]

end Xinghan.Marked.Contact.Span
