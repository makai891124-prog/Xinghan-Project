import ThirteenPulseResult

/-! 从所有三角面中只取一个顶点在控制分量内的面。记录它的有向对边。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

noncomputable def draw (J M : V → Prop) (x a b : V) : List (Edge V) :=
  if J x ∧ M x ∧ ¬J a ∧ ¬J b then [(a,b)] else []

noncomputable def arc (J M : V → Prop) (t : Face V) :=
  draw J M t.1 t.2.1 t.2.2 ++ draw J M t.2.1 t.2.2 t.1 ++ draw J M t.2.2 t.1 t.2.1

noncomputable def belt (fs : List (Face V)) (J M : V → Prop) := fs.flatMap (arc J M)

theorem belt_cons (t : Face V) (fs : List (Face V)) (J M : V → Prop) :
    belt (t :: fs) J M = arc J M t ++ belt fs J M := List.flatMap_cons

theorem mem_draw : (a,b) ∈ draw J M x y z ↔
    J x ∧ M x ∧ ¬J a ∧ ¬J b ∧ a = y ∧ b = z := by
  unfold draw
  split <;> simp_all <;> grind only

theorem mem_belt : (a,b) ∈ belt fs J M ↔
    ∃ x, CyclicFace fs x a b ∧ J x ∧ M x ∧ ¬J a ∧ ¬J b := by
  unfold belt
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,j,k⟩,m,r⟩
    simp only [arc,List.mem_append,mem_draw] at r
    unfold CyclicFace
    rcases r with (p|p)|p
    · exact ⟨i,by grind only⟩
    · exact ⟨j,by grind only⟩
    exact ⟨k,by grind only⟩
  rintro ⟨x,m,p,q,l,r⟩
  rcases m with w|w|w <;> exact ⟨_,w,by simp [arc,draw,p,q,l,r]⟩

theorem draw_value (J M : V → Prop) (x a b : V) (W : V → V → Int) :
    total (draw J M x a b) W = if J x ∧ M x ∧ ¬J a ∧ ¬J b then W a b else 0 := by
  unfold draw
  split <;> simp [total]

end Xinghan.Joint.Shore
