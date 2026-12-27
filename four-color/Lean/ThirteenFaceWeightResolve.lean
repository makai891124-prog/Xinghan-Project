import ThirteenFaceWeightRestore

/-! 任意有支撑整数环流由这张固定面表中的面直接生成，全程不换三角形。 -/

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

theorem resolve {G : Graph V} {fs : List (Face V)} {D : List (Edge V)}
    (h : ready G s a fs) (m : circulationOn G D)
    (b : degreeSum G.edge s + 2 ≤ 2 * (s.length + fs.length)) :
    ∃ T, weights fs D T := by
  by_cases p : fs = []
  · subst fs
    simp only [List.length_nil,Nat.add_zero] at b
    have k := m.tree_zero (h.linked.tree h.finite b)
    exact ⟨fun _ _ => 0,fun _ _ _ => rfl,fun _ _ _ _ _ _ _ _ => rfl,
      fun i j => by simp only [Int.sub_self,k]⟩
  obtain ⟨x,y,g⟩ := open_flow h.parts p
  have f := positive_mem g
  obtain ⟨t,w,r⟩ := List.mem_flatMap.mp f
  have l := h.real _ w
  have len := rest_length h.once f
  have e := degree_drop h.finite (h.real.pivot f).choose_spec.1
  obtain ⟨ts,d,k⟩ := signed l (flow D x y)
  have z := m.reduce d (show flow (ts.flatMap sides) x y = flow D x y by
    rw [k,unit_on l r,Int.mul_one])
  obtain ⟨T,u⟩ := resolve (h.drop g) z (by omega)
  exact ⟨_,restore l h.once w r k u⟩
termination_by fs.length
decreasing_by omega

theorem on_disc (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : circulationOn (cut (reduced G v fs) v) D) : ∃ T, weights fs D T := by
  obtain ⟨s,r⟩ := roster_exists fs
  have u := side_budget w q r
  have t := disc_bound w q.1 r
  exact resolve (prepared w q r) m (by omega)

end Xinghan.Joint.FaceWeight
