import TreeTriangular

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

def tape : (T : Shape) → Field T → List Digit
  | leaf, _ => []
  | fork l r, x => tape l (lhs x) ++ pivot x :: tape r (rhs x)

lemma tape_length (T : Shape) (x : Field T) : (tape T x).length = deg T := by
  induction T with
  | leaf => rfl
  | fork l r il ir =>
    simp only [tape,List.length_append,List.length_cons,il,ir,deg]
    omega

lemma cut_tape {x y u v : List Digit} (s : x.length = y.length)
    (m : x ++ a :: u = y ++ b :: v) : x = y ∧ a = b ∧ u = v := by
  have e := congrArg (List.take x.length) m
  rw [List.take_left,s,List.take_left] at e
  rw [e,List.append_cancel_left_eq,List.cons.injEq] at m
  exact ⟨e,m⟩

theorem tape_inj (T : Shape) : Injective (tape T) := by
  induction T with
  | leaf =>
    intro x y _
    funext i
    exact Empty.elim i
  | fork l r il ir =>
    intro x y e
    rw [tape,tape] at e
    obtain ⟨d,n,m⟩ := cut_tape ((tape_length _ _).trans (tape_length _ _).symm) e
    exact ext_field (il d) n (ir m)

theorem tape_onto (T : Shape) (w : List Digit) (h : w.length = deg T) :
    ∃ x : Field T, tape T x = w := by
  induction T generalizing w with
  | leaf =>
    refine ⟨0,?_⟩
    exact (List.eq_nil_of_length_eq_zero h).symm
  | fork l r il ir =>
    rw [deg] at h
    have t : (w.take (deg l)).length = deg l := by rw [List.length_take]; omega
    have d : (w.drop (deg l)).length = deg r + 1 := by rw [List.length_drop]; omega
    have k := List.take_append_drop (deg l) w
    obtain ⟨p,g⟩ := il _ t
    cases y : w.drop (deg l) with
    | nil => simp [y] at d
    | cons a u =>
      rw [y,List.length_cons,Nat.succ.injEq] at d
      obtain ⟨q,f⟩ := ir _ d
      exact ⟨put p a q,by rw [tape,lhs_put,pivot_put,rhs_put,g,f,←y]; exact k⟩

def reorder (h : deg T = deg U) (x : Field T) : Field U :=
  Classical.choose (tape_onto U (tape T x) ((tape_length _ _).trans h))

theorem reorder_eq (h : deg T = deg U) (x : Field T) :
    tape U (reorder h x) = tape T x :=
  Classical.choose_spec (tape_onto U _ ((tape_length T x).trans h))

end Canopy

end Xinghan.Plane
