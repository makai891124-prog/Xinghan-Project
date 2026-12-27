import ThirteenEliminateStrip

/-! 用同一张三角形的正向或反向重复，精确补回给定边上的任意整数。 -/

namespace Xinghan.Joint.Eliminate

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore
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


theorem validFaces.supports_flow (p : validFaces G fs) (n : flow (fs.flatMap sides) x y ≠ 0) :
    G.edge x y := by
  obtain ⟨i,m,h⟩ := nonzero_uses n
  exact used_real p m h

theorem validFaces.copies {e₀ : Int} (e : realFace G (x,y,z))
    (u : flow (sides (x,y,z)) a b = e₀) (n : Nat) :
    ∃ ts, validFaces G ts ∧ flow (ts.flatMap sides) a b = (n : Int) * e₀ := by
  induction n with
  | zero => exact ⟨[],fun _ h => (List.not_mem_nil h).elim,by simp [flow,total]⟩
  | succ n ih =>
    obtain ⟨ts,m,h⟩ := ih
    refine ⟨(x,y,z) :: ts,?_,?_⟩
    · intro i t
      rcases List.mem_cons.mp t with rfl|r
      · exact e
      exact m i r
    rw [flow_head,u,h,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

theorem integer_faces (xy : G.edge x y) (yz : G.edge y z) (zx : G.edge z x) (n : Int) :
    ∃ ts, validFaces G ts ∧ flow (ts.flatMap sides) x y = n := by
  have u : x ≠ y := by rintro rfl; exact G.irr _ xy
  have t : y ≠ z := by rintro rfl; exact G.irr _ yz
  have s : z ≠ x := by rintro rfl; exact G.irr _ zx
  by_cases p : 0 ≤ n
  · have k : realFace G (x,y,z) := ⟨xy,yz,zx⟩
    obtain ⟨ts,m,h⟩ := validFaces.copies (e₀ := 1) (a := x) (b := y) k
      (by simp only [sides,flow,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,unitEdge,unitOf]; grind only) n.toNat
    exact ⟨ts,m,by omega⟩
  have k : realFace G (y,x,z) := ⟨G.symm xy,G.symm zx,G.symm yz⟩
  obtain ⟨ts,m,h⟩ := validFaces.copies (e₀ := -1) (a := x) (b := y) k
    (by simp only [sides,flow,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,unitEdge,unitOf]; grind only) (-n).toNat
  exact ⟨ts,m,by omega⟩

end Xinghan.Joint.Eliminate
