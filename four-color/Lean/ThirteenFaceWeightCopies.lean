import ThirteenFibreResult

/-! 剥去指定面之前，先把其中一边的整数净量放到该面的三条边。 -/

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

theorem unit_on (p : realFace G t) (m : (x,y) ∈ sides t) :
    flow (sides t) x y = 1 := by
  obtain ⟨z,r⟩ := from_side m
  have s (a b c : V) (g : realFace G (a,b,c)) : a ≠ b ∧ b ≠ c ∧ c ≠ a :=
    ⟨fun e => G.irr b (e ▸ g.1),fun e => G.irr c (e ▸ g.2.1),fun e => G.irr a (e ▸ g.2.2)⟩
  rcases r with rfl|rfl|rfl <;> obtain ⟨q,d,e⟩ := s _ _ _ p <;>
    simp only [sides,flow,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,unitEdge,unitOf] <;>
    grind only

theorem only_one (p : realFace G t) (m : (x,y) ∈ sides t) : (y,x) ∉ sides t := by
  intro r
  have l := unit_on p m
  have g := unit_on p r
  rw [flow_skew] at g
  omega

theorem multiple (p : realFace G t) (n : Nat) : ∃ ts, validFaces G ts ∧
    ∀ i j, flow (ts.flatMap sides) i j = (n : Int) * flow (sides t) i j := by
  induction n with
  | zero => exact ⟨[],fun _ h => (List.not_mem_nil h).elim,by simp [flow,total]⟩
  | succ n ih =>
    obtain ⟨ts,m,h⟩ := ih
    refine ⟨t :: ts,fun k r => ?_,fun i j => ?_⟩
    · rcases List.mem_cons.mp r with rfl|g
      · exact p
      exact m k g
    rw [flow_head,h,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

end Xinghan.Joint.FaceWeight
