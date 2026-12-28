import FourteenStripFlowFlux

/-! 内部边的方向只比较两侧第三点属于哪一簇。同簇抵消，异簇给出恰好一个方向。 -/

namespace Xinghan.Joint.StripFlow

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}

def arc (fs : List (Face V)) (L M : V → Prop) (x y : V) :=
  cross L M x y ∧ (∃ z, CyclicFace fs x y z ∧ M z) ∧ (∃ w, CyclicFace fs y x w ∧ L w)

theorem turn_around (e : arc fs L M x y) : arc fs M L y x := by
  exact ⟨by unfold cross at *; rcases e.1 with h|h <;> grind only,e.2.2,e.2.1⟩

theorem internal (m : sheet G v Y fs) (e : arc fs L M x y) :
    (cut G v).edge x y := by
  obtain ⟨z,f,_⟩ := e.2.1
  exact (tri_edges m.shortest.1.1 f).1

theorem only_way (m : sheet G v Y fs) (b : banks fs L M)
    (e : arc fs L M x y) : ¬arc fs L M y x := by
  intro d
  obtain ⟨z,t,l⟩ := e.2.2
  obtain ⟨w,f,h⟩ := d.2.1
  have r := Core.one_third m.wheel m.shortest (rotate (rotate f)) (rotate (rotate t))
  exact b.apart _ l (r ▸ h)

theorem across (m : sheet G v Y fs) (b : banks fs L M)
    (t : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (h : net fs L M p x y < 0) :
    (arc fs L M x y ∧ p x < p y) ∨ (arc fs L M y x ∧ p y < p x) := by
  rw [net,measure m t,measure m f] at h
  have a : cross L M x y ↔ cross L M y x := by unfold cross; grind only
  have r := b.cover _ _ _ t
  have s := b.cover _ _ _ f
  by_cases k : M z
  · left
    have i : cross L M x y ∧ M z ∧ ¬ M w ∧ p x < p y := by grind only
    exact ⟨⟨i.1,⟨_,t,k⟩,⟨_,f,(s (a.mp i.1)).resolve_right i.2.2.1⟩⟩,i.2.2.2⟩
  right
  have i : cross L M y x ∧ M w ∧ p y < p x := by grind only
  exact ⟨⟨i.1,⟨_,f,i.2.1⟩,⟨_,t,(r (a.mpr i.1)).resolve_right k⟩⟩,i.2.2⟩

end Xinghan.Joint.StripFlow
