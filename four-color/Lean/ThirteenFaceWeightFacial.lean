import ThirteenFaceWeightHeld

/-! 最短表可见部分的每个实三角形都在表中出现，方向由表决定。 -/

namespace Xinghan.Joint.FaceWeight

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed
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

variable {t t' : Face V} {π : V → V}

theorem closed_three (m : realFace G t) : circulationOn G (sides t) := by
  have h : validFaces G [t] := by simpa [validFaces] using m
  have e : [t].flatMap sides = sides t := by simp
  rw [←e]
  exact ⟨circulation _,fun _ _ => h.supports_flow⟩

theorem facial (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : realFace (cut (reduced G v fs) v) (a,b,c)) :
    CyclicFace fs a b c ∨ CyclicFace fs b a c := by
  let H := cut (reduced G v fs) v
  let K := fun i => i = a ∨ i = b ∨ i = c
  obtain ⟨T,p⟩ := on_disc w q (closed_three m)
  have one := unit_on m (x := a) (y := b) (by simp [sides])
  obtain ⟨z,n,g⟩ := p.corner (a := a) (b := b) (by omega)
  have cl : ∀ i j, K i → K j → i ≠ j → H.edge i j := by
    have f : H.edge a b := m.1
    have l : H.edge b c := m.2.1
    have r : H.edge c a := m.2.2
    have := H.symm f
    have := H.symm l
    have := H.symm r
    unfold K
    grind only
  have off (i : V) (k : ¬K i) (j : V) : flow (sides (a,b,c)) i j = 0 := by
    apply unused
    simp only [K,uses,sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at *
    grind only
  have h := p.held w q cl off (x := a) (.inl rfl) n
  have k : z ≠ a ∧ z ≠ b := by
    rcases g with r|r <;> obtain ⟨_,l,d⟩ := read_cyclic q.1 r <;>
      constructor <;> rintro rfl <;> apply (cut G v).irr _ <;> assumption
  have : z = c := (h.resolve_left k.1).resolve_left k.2
  rwa [←this]

end Xinghan.Joint.FaceWeight
