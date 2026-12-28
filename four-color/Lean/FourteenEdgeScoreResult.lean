import FourteenEdgeScorePair

/-! 不添顶点、不要求三角形或连通性，直接在原图每条边上使用同一个二次式。 -/

namespace Xinghan.Joint.EdgeScore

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
open Xinghan.Joint.Orders (odd reduced unit reading)
open Xinghan.Joint.FiveScalar (unpack)

def accepts (G : Graph V) (P : Int → Prop) :=
  ∃ u : V → Int, ∀ x y, G.edge x y → ∃ w, P (energy (u x) (u y) w)

def scaled (k : Int) := ∃ d : Int, d ≠ 0 ∧ k = 20*d*d

theorem twenty (a : Proper G.edge g) : accepts G (fun k => k = 20) := by
  refine ⟨Moments.weigh ∘ g,fun _ _ t => ?_⟩
  obtain ⟨w,k,_⟩ := ten_edge (a _ _ t)
  exact ⟨w,k⟩

theorem chain (G : Graph V) : (accepts G (fun k => k = 20) → accepts G scaled) ∧
    (accepts G scaled → accepts G odd) := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,fun _ _ e => (h _ _ e).imp (fun _ t => ⟨1,by omega,t⟩)⟩
  rintro ⟨u,h⟩
  refine ⟨u,fun _ _ e => ?_⟩
  obtain ⟨w,d,j,k⟩ := h _ _ e
  refine ⟨w,?_⟩
  rw [k,show 20*d*d = 2*(10*d*d) by grind only]
  exact twice (Orders.scale_ten j)

theorem restore (a : accepts G odd) : Colorable G.edge := by
  obtain ⟨u,h⟩ := a
  refine ⟨code ∘ u,fun x y e => ?_⟩
  obtain ⟨w,k⟩ := h _ _ e
  exact (changes k).2.2

theorem exact (G : Graph V) : Colorable G.edge ↔ accepts G odd :=
  ⟨fun ⟨_,h⟩ => (chain G).2 ((chain G).1 (twenty h)), restore⟩

theorem fixed (G : Graph V) : Colorable G.edge ↔ accepts G (fun k => k = 20) :=
  ⟨fun ⟨_,h⟩ => twenty h,fun a => restore ((chain G).2 ((chain G).1 a))⟩

theorem flexible (G : Graph V) : Colorable G.edge ↔ accepts G scaled :=
  ⟨fun ⟨_,h⟩ => (chain G).1 (twenty h),fun a => restore ((chain G).2 a)⟩

def target (P : Int → Prop) :=
  ∀ (V : Type) (G : Graph V) (s : List V), Planar G → Supports G s → accepts G P

theorem four_iff_edges : FourColor ↔ target odd :=
  ⟨fun h V G s p u => (exact G).mp (h V G s p u),
    fun h V G s p u => (exact G).mpr (h V G s p u)⟩

theorem four_iff_twenty : FourColor ↔ target (fun k => k = 20) :=
  ⟨fun h V G s p u => (fixed G).mp (h V G s p u),
    fun h V G s p u => (fixed G).mpr (h V G s p u)⟩

end Xinghan.Joint.EdgeScore
