import FourteenFiveScalarFive

/-! 一个余数为零或两个余数相同都会使整张三角形归零。 -/

namespace Xinghan.Joint.FiveScalar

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

theorem dark (h : 5 ∣ score α β γ) (e : 5 ∣ α) : 5 ∣ β ∧ 5 ∣ γ := by
  obtain ⟨t,k⟩ := h
  obtain ⟨a,u⟩ := e
  have i : 5 ∣ (2*β+γ) * (2*β+γ) - 2*γ*γ := by
    refine ⟨2*t - γ*γ - 4*a*(α+β+γ),?_⟩
    unfold score gapValue at k
    grind only
  obtain ⟨p,q⟩ := anisotropic i
  omega

theorem collision (h : 5 ∣ score α β γ) (e : α % 5 = β % 5) : 5 ∣ α := by
  have w : 5 ∣ α - β := by omega
  obtain ⟨c,u⟩ := w
  obtain ⟨t,k⟩ := h
  have z : 5 ∣ (2*(α+γ)) * (2*(α+γ)) - 2*α*α := by
    refine ⟨2*t - 2*α*α + 4*c*(β+2*α+γ),?_⟩
    unfold score gapValue at k
    grind only
  exact (anisotropic z).2

theorem swap (α β γ : Int) : score α β γ = score β α γ := by
  unfold score gapValue
  grind only

theorem roll (α β γ : Int) : score α β γ = score β γ α := by
  unfold score gapValue
  grind only

def light (G : Graph V) (u : V → Int) :=
  ∀ x y z, tri G x y z → 5 ∣ score (u x) (u y) (u z)

def nontrivial (G : Graph V) (u : V → Int) :=
  ∃ x y, G.edge x y ∧ ¬5 ∣ u x

theorem propagate (m : net G) (h : light G u₁) (e : nontrivial G u₁)
    (r : G.edge x y) : ¬5 ∣ u₁ x := by
  intro i
  let P a b c := 5 ∣ u₁ a ∧ 5 ∣ u₁ b ∧ 5 ∣ u₁ c
  have j : spread G P :=
    ⟨fun _ _ _ _ n => ⟨n.2.1,n.1,n.2.2⟩,fun _ _ _ _ n => ⟨n.2.1,n.2.2,n.1⟩,
      fun _ _ _ _ _ f n => ⟨n.1,dark (h _ _ _ f) n.1⟩⟩
  obtain ⟨z,t⟩ := m.cover _ _ r
  obtain ⟨a,b,k,p⟩ := e
  obtain ⟨c,f⟩ := m.cover _ _ k
  exact p (m.linked P j _ _ _ t ⟨i,dark (h _ _ _ t) i⟩ _ _ _ f).1

end Xinghan.Joint.FiveScalar
