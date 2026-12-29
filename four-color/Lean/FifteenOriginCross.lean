import FifteenOriginShape

/-!
用四次严格转向检查两个端点互异的线段是否交叉。原图无三点共线时，这些判断以及点的互异性均可保持。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {x y : S → Int} {m r : Int} {i j k : S} {A : S → S → Prop}

def crosses (x y : S → Int) (i j k l : S) :=
  (0 < orient x y i j k ↔ ¬0 < orient x y i j l) ∧
  (0 < orient x y k l i ↔ ¬0 < orient x y k l j)

def Regular (x y : S → Int) :=
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → orient x y i j k ≠ 0

def Separate (i j k l : S) :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

def Noncrossing (A : S → S → Prop) (x y : S → Int) :=
  ∀ i j k l, A i j → A k l → Separate i j k l → ¬crosses x y i j k l

variable {X Y : S → Int}

theorem regular_moves (w : Regular x y) (o : order x y X Y) : Regular X Y := by
  intro a b c g h u z
  have r := w a b c g h u
  by_cases q : 0 < orient x y a b c
  · have t := o a b c q; omega
  have t := o a c b (by rw [reverse_turn]; omega)
  rw [reverse_turn] at t
  omega

theorem cross_eq {l : S} (w : Regular x y) (o : order x y X Y) (s : Separate i j k l) :
    crosses X Y i j k l ↔ crosses x y i j k l := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  rw [crosses,crosses,signed o (w _ _ _ a d (Ne.symm b)),signed o (w _ _ _ a e (Ne.symm c)),
    signed o (w _ _ _ f (Ne.symm c) b),signed o (w _ _ _ f (Ne.symm e) d)]

theorem noncross (w : Regular x y) (o : order x y X Y) (p : Noncrossing A x y) :
    Noncrossing A X Y := fun _ _ _ _ e f s t => p _ _ _ _ e f s ((cross_eq w o s).mp t)

def DistinctPoints (x y : S → Int) := ∀ i j, i ≠ j → x i ≠ x j ∨ y i ≠ y j

theorem strict_shift {u : S → Int} (s : 2≤r) (h : ones u) (e : x i ≠ x j) :
    grow r x u i ≠ grow r x u j := by
  rcases Int.lt_or_gt_of_ne e with t|t
  · exact Int.ne_of_lt (same_side s h t)
  exact Ne.symm (Int.ne_of_lt (same_side s h t))

theorem distinct {u v : S → Int} (s : 2≤r) (hu : ones u) (hv : ones v)
    (t : DistinctPoints x y) : DistinctPoints (grow r x u) (grow r y v) := by
  intro a b e
  exact (t _ _ e).imp (strict_shift s hu) (strict_shift s hv)

end Xinghan.Marked.Moving
