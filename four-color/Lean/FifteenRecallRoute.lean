import FifteenRecallDeadline

/-!
把每个命令字重新放进同一族实际面表。按时间从旧到新执行，局部步子始终符合相邻限制。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

open Latitude
open Xinghan.Boundary (Color)

def trail (x : Fin n) : List Bool → Nat → Fin n
  | [], _ => x
  | d::w, l => if l≤w.length then trail x w l else slide (trail x w w.length) d

theorem before (x : Fin n) (d : Bool) (hi : i≤w.length) :
    trail x (d::w) i = trail x w i := by rw [trail,ite_eq_left hi]

theorem final_step (x : Fin n) (d : Bool) (w : List Bool) :
    trail x (d::w) (w.length+1) = slide (trail x w w.length) d := by
  rw [trail,ite_eq_right (by omega : ¬w.length+1≤w.length)]

theorem start_at (x : Fin n) (w : List Bool) : trail x w 0 = x := by
  induction w with
  | nil => rfl
  | cons d w ih => exact (before _ d (Nat.zero_le _)).trans ih

theorem path (x : Fin n) (w : List Bool) : Path (trail x w) (w.length+1) := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons d w ih =>
    intro i hi
    simp only [List.length_cons] at hi
    rw [before x d (by omega : i≤w.length)]
    by_cases e : i=w.length
    · rw [e,final_step]; exact slides _ _
    rw [before x d (by omega : i+1≤w.length)]
    exact ih i (by omega)

theorem slants_cut (x : Fin n) (d : Bool) (hi : i≤w.length) :
    slants (trail x (d::w)) i = slants (trail x w) i := by
  unfold slants
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [Compass.plusInt,Compass.plusInt,ih (by omega),slideAt,slideAt,
      before x d (by omega : j≤w.length),before x d hi]

theorem slants_end (h : 2≤n) (x : Fin n) (w : List Bool) :
    slants (trail x w) w.length = sl w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.length_cons]
    change slants (trail x (d::w)) w.length + slideAt (trail x (d::w)) w.length = _
    rw [slants_cut x d (Nat.le_refl _),ih,slideAt,before x d (Nat.le_refl _),final_step]
    cases d
    · simp [slide,sl]
    simp [slide,Ne.symm (moves_back h _),sl]


theorem returns (h : 2≤n) (x : Fin n) (z : Color) (w : List Bool) :
    (trail x w w.length=x ∧ spin (trail x w) z w.length=z) ↔ Home n w := by
  have e := return_both h (path x w) (Nat.lt_succ_self _) z
  rw [start_at,slants_end h,Int.dvd_iff_emod_eq_zero,← Int.natCast_emod] at e
  rw [e,Home,clock,Prod.mk.injEq]
  have l := counts w
  omega

theorem real_pair (h : 3≤n) (o : n%2=1) (x : Fin n) (w : List Bool) :
    Latitude.Minimum (by omega : 2≤n) (k:=w.length)
      (changed (trail x w),compiled (trail x w) (true,true)) ∧
    Needle.Signal (Needle.rings n w.length) (Needle.seam w.length (trail x w))
      (Needle.tip w.length (trail x w)) := by
  have u : 2≤n := by omega
  have z := path x w
  exact ⟨⟨solves u o z _,Nat.le_of_eq (unit_cost ..)⟩,Needle.ring_signal u o z⟩

end Xinghan.Marked.Recall
