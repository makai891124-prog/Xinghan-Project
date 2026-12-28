import FourteenNineTrimRows

/-! 逐一读给定九点图的十四条内边。只核验给出的着色见证，未搜索着色。 -/

namespace Xinghan.Joint.NineTrim

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream


open Xinghan.Joint.ExchangeDisk
open Xinghan.Joint.ExchangeDisk.Point
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.CommonEdge (fromPanel)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.SquareStep (feeds narrow label small centered)
open Xinghan.Joint.FrozenRoutes (code)
variable {g : Point → Color} {F : Point → Point → Int}

open Xinghan.Joint.NineSigns (same cells)

abbrev Contact := Point × Point × Point × Point

def joints : List Contact :=
  [(Q,U,P,S),(U,P,Q,V),(S,Q,R,U),(S,U,Q,I),(S,I,U,T),(I,U,S,W),(T,I,S,W),
    (U,V,P,W),(V,P,U,T),(U,W,V,I),(W,V,U,T),(I,W,U,T),(T,W,I,V),(T,V,W,P)]

noncomputable def list (g : Point → Color) : List (Edge Point) :=
  joints.filterMap fun u =>
    let (x,y,z,w) := u
    if row (fromPanel g) (x,y,z) = row (fromPanel g) (y,x,w) then some (x,y) else none

theorem actual (x y z w : Point) (i : (x,y,z,w) ∈ joints) :
    CyclicFace cells x y z ∧ CyclicFace cells y x w := by
  simp only [joints,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at i
  rcases i with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp [CyclicFace,cells]

theorem old :
    list (initial false) = [(S,U),(U,W),(T,W)] ∧
    list (initial true) = [(S,U),(U,V),(T,V)] := by
  exact ⟨rfl,rfl⟩

theorem removed (t : Bool) : list (revised t) = [] ∧ list out = [] := by
  cases t <;> exact ⟨rfl,rfl⟩

end Xinghan.Joint.NineTrim
