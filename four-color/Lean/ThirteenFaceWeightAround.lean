import ThirteenFaceWeightResolve

/-! 环流没有经过的顶点，所有相邻面的整数系数都相同。相邻两面必须读取同一条边的两个有向位置。 -/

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

theorem weights.present (p : weights fs D T) (n : T z a ≠ 0) :
    (z,a) ∈ fs.flatMap sides := Classical.byContradiction fun o => n (p.away _ _ o)

theorem weights.touch (p : weights fs D T) (n : T z a ≠ 0) : touches fs z a := by
  obtain ⟨t,g,r⟩ := List.mem_flatMap.mp (p.present n)
  exact ⟨_,g,.inl r⟩

theorem weights.cycle (p : weights fs D T) (m : CyclicFace fs a z b) : T a z = T z b := by
  rcases m with m|m|m <;> exact p.same _ m a z z b (by simp [sides]) (by simp [sides])

theorem weights.flat (p : weights fs D T) (m : ∀ i, flow D z i = 0) (i : V) :
    T z i = T i z := by
  have g := p.net z i
  rw [m] at g
  omega

theorem weights.around (p : weights fs D T) (w : Fixed.Wheel G v Y)
    (q : Surgery.minimum (cut G v) Y fs) (m : ∀ i, flow D z i = 0)
    (a₀ : touches fs z a) (b₀ : touches fs z b) : T z a = T z b := by
  apply Classical.byContradiction
  intro n
  obtain ⟨i,j,l,r,b|b⟩ := intrinsic_links w q z (fun i => T z a = T z i)
    ⟨a,a₀,rfl⟩ ⟨b,b₀,n⟩
  · exact r (l.trans ((p.flat m i).trans (p.cycle b)))
  have y := p.cycle (a := j) (z := z) (b := i) (by unfold CyclicFace at b ⊢; grind only)
  exact r (l.trans (y.symm.trans (p.flat m j).symm))

end Xinghan.Joint.FaceWeight
