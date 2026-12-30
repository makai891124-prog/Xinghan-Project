import RimProbeRows

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Shadow (Seat)
open Shadow.Seat
open Classical
variable {V : Type} {R : V → V → Prop} {S : Finset V} {A : Reduction.Graph V}
variable {x : V} {y : Seat → V} {f : V → Hue} {l : List Ink}


variable [Fintype V]

/-- This uses the existing five-step return theorem, in the same graph. -/
lemma main_pair (k : Fixed.Wheel A x y) (bad : ¬ Boundary.Colorable A.edge)
    (h : Boundary.Colorable (Reduction.cut A x).edge) :
    ∃ f : V → Hue, Fixed.Good A x f ∧ f (y p) = f (y r) ∧
        f (y q) ≠ f (y s) ∧ f (y q) ≠ f (y t) := by
  have pos : 0 < (everyRecord A x).card := by
    obtain ⟨f,h⟩ := h
    exact Finset.card_pos.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [uniform_edge k bad,edge_rows] at pos
  obtain ⟨f,b⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left pos)
  obtain ⟨j,m,r⟩ := Finset.mem_filter.mp b
  have n := k.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  refine ⟨f,(Finset.mem_filter.mp j).2,r,?_,?_⟩
  · intro d
    exact n.2.1.2.1 (m _ (k.spoke s) d.symm).symm
  intro d
  exact n.2.1.2.2 (m _ (k.spoke t) d.symm).symm

lemma block_join (k : Fixed.Wheel A x y) (bad : ¬ Boundary.Colorable A.edge)
    (h : Boundary.Colorable (Reduction.cut A x).edge) :
    ready (joined (actual A x y)) 3 := by
  obtain ⟨f,g,d,_⟩ := main_pair k bad h
  have v := visible k g
  rw [display,d] at v
  exact ⟨_,join_word v,rfl⟩

lemma block_pop (k : Fixed.Wheel A x y) (bad : ¬ Boundary.Colorable A.edge)
    (h : Boundary.Colorable (Reduction.cut A x).edge) :
    Four (popped (actual A x y)) := by
  constructor
  · obtain ⟨f,g,d,_⟩ := main_pair (k.view s) bad h
    change f (y s) = f (y p) at d
    have v := visible k g
    have j : paint (f (y p)) ≠ paint (f (y r)) := by rw [←d];exact v.2.2.2.1.symm
    exact ⟨_,_,_,_,pop_word v j,congrArg paint d.symm⟩
  · obtain ⟨f,g,d,_⟩ := main_pair (k.view r) bad h
    change f (y r) = f (y t) at d
    have v := visible k g
    have j : paint (f (y p)) ≠ paint (f (y r)) := by rw [d];exact v.2.2.2.2.2.symm
    exact ⟨_,_,_,_,pop_word v j,congrArg paint d⟩
  · obtain ⟨f,g,_,i,j⟩ := main_pair (k.view t) bad h
    exact ⟨_,_,_,_,pop_word (visible k g) (paint.injective.ne i),paint.injective.ne j⟩
  obtain ⟨f,g,_,i,j⟩ := main_pair (k.view q) bad h
  exact ⟨_,_,_,_,pop_word (visible k g) (paint.injective.ne j).symm,paint.injective.ne i⟩

end Frontier

end Xinghan.Plane
