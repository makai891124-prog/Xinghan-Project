import FourteenOrdersScale

/-! 统一平方和、任意分母和逐面各选阶数三种版本。每条边被三角形覆盖就够。 -/

namespace Xinghan.Joint.Orders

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

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}
open Xinghan.Joint.Moments (score equal_score gapValue extend)
open Xinghan.Joint.FiveScalar (dark swap roll collision unpack)
variable {n q r : Nat}

def constant (G : Graph V) := ∃ u, equal_score G u 10

def rational (G : Graph V) := ∃ (u : V → Int) (d : Int), d ≠ 0 ∧ equal_score G u (10*d*d)

def local_scale (G : Graph V) :=
  ∃ u : V → Int, ∀ x y z, tri G x y z →
    ∃ d : Int, d ≠ 0 ∧ score (u x) (u y) (u z) = 10*d*d

def variable_order (G : Graph V) := ∃ u, opens G u

theorem chain (G : Graph V) : (Colorable G.edge → constant G) ∧
    (constant G → rational G) ∧ (rational G → local_scale G) ∧
    (local_scale G → variable_order G) := by
  refine ⟨fun ⟨_,a⟩ => ⟨_,Moments.ten a⟩,?_,?_,?_⟩
  · rintro ⟨u,h⟩
    exact ⟨u,1,by omega,h⟩
  · rintro ⟨u,d,e,h⟩
    exact ⟨u,fun _ _ _ t => ⟨d,e,h _ _ _ t⟩⟩
  rintro ⟨u,h⟩
  refine ⟨u,fun x y z t => ?_⟩
  obtain ⟨d,e,k⟩ := h _ _ _ t
  rw [k]
  exact scale_ten e

theorem exact (m : covered G) : Colorable G.edge ↔ variable_order G := by
  obtain ⟨a,b,c,d⟩ := chain G
  exact ⟨fun h => d (c (b (a h))),fun ⟨_,h⟩ => ⟨_,restore m h⟩⟩

theorem fixed (m : covered G) : Colorable G.edge ↔ constant G := by
  obtain ⟨a,b,c,d⟩ := chain G
  exact ⟨a,fun h => (exact m).mpr (d (c (b h)))⟩

theorem scaled (m : covered G) : Colorable G.edge ↔ rational G := by
  obtain ⟨a,b,c,d⟩ := chain G
  exact ⟨fun h => b (a h),fun h => (exact m).mpr (d (c h))⟩

theorem changing (m : covered G) : Colorable G.edge ↔ local_scale G := by
  obtain ⟨a,b,c,d⟩ := chain G
  exact ⟨fun h => c (b (a h)),fun h => (exact m).mpr (d h)⟩

theorem four_iff_ten : FourColor ↔ Moments.target @constant :=
  Moments.reduction (fun m => fixed m.cover)

theorem four_iff_rational : FourColor ↔ Moments.target @rational :=
  Moments.reduction (fun m => scaled m.cover)

theorem four_iff_odd : FourColor ↔ Moments.target @variable_order :=
  Moments.reduction (fun m => exact m.cover)

end Xinghan.Joint.Orders
