import ThirteenFaceWeightQuiet

/-! 环流支撑在一个团内时，所有非零面系数也只在该团内。否则可借这个团缩短面表。 -/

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

theorem weights.held (p : weights fs D T) (w : Fixed.Wheel G v Y)
    (q : Surgery.minimum (cut G v) Y fs)
    (cl : ∀ a b, K a → K b → a ≠ b → (cut (reduced G v fs) v).edge a b)
    (m : ∀ z, ¬K z → ∀ i, flow D z i = 0)
    (k : K x) (n : ¬quiet T a) : K a := by
  let A := fun u => K u ∨ quiet T u
  have h : seam (cut (reduced G v fs) v) A K := by
    refine ⟨cl,?_⟩
    intro u v₀ y e g
    have d : ¬K v₀ := fun t => e (.inl t)
    rcases y with z|z
    · exact z
    have r := (all_edges w q).mpr (reduced_edge.mp g)
    have c := (p.flat (m _ d) u).trans (z v₀)
    exact (e (.inr (p.silence w q (m _ d) (touched_flip r) c))).elim
  have f : ∀ i, A (Y i) :=
    fun i => or_iff_not_imp_left.mpr fun t => p.at_rim w q i (m _ t)
  exact ((reduced_min w q).kept (rim_clean w) h f k (p.seen n)).resolve_right n

theorem weights.corner (p : weights fs D T) (f : flow D a b ≠ 0) :
    ∃ x, ¬quiet T x ∧ (CyclicFace fs a b x ∨ CyclicFace fs b a x) := by
  have k := p.net a b
  have each {i j} (e : T i j ≠ 0) :
      ∃ x, ¬quiet T x ∧ CyclicFace fs i j x := by
    obtain ⟨t,l,q⟩ := List.mem_flatMap.mp (p.present e)
    obtain ⟨x,u⟩ := from_side q
    have c : CyclicFace fs i j x := by unfold swings at u; unfold CyclicFace; grind only
    have r := p.cycle c
    have y := p.cycle (a := j) (z := x) (b := i) (by unfold CyclicFace at *; grind only)
    exact ⟨x,fun n => e (r.trans (y.trans (n i))),c⟩
  by_cases h : T a b = 0
  · obtain ⟨x,r,l⟩ := each (i := b) (j := a) (by omega)
    exact ⟨_,r,.inr l⟩
  obtain ⟨x,r,l⟩ := each h
  exact ⟨_,r,.inl l⟩

end Xinghan.Joint.FaceWeight
