import JoinPulse

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}


structure Probe (G : Hypermap D) (M : D → Bool) (g : D → Bit) : Prop where
  face : ∀ x, g (G.face x) = g x
  gate : ∀ x, M x = true → g (G.edge x) = g x

variable [Fintype D]

theorem Sent.vanish (h : G.Plain) (p : Sent G M f) (q : Probe G M g) :
    ∑ x, f x * g x = 0 := by
  obtain ⟨u,v,r,s⟩ := p
  have i : ∑ x, u (G.face x) * g x = ∑ x, u x * g x := by
    apply Fintype.sum_bijective G.face
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.faceI,rfl⟩)
    intro x
    rw [q.face]
  have j : ∑ x, v (G.edge x) * g x = ∑ x, v x * g x := by
    apply Fintype.sum_bijective G.edge
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩)
    intro x
    cases e : M (G.edge x) with
    | false => rw [r _ e,zero_mul,zero_mul]
    | true =>
      have y := q.gate _ e
      rw [G.plain_eq h] at y
      rw [y]
  simp only [s,add_mul,Finset.sum_add_distrib,i,j,double,add_zero]

def Quiet (G : Hypermap D) (M : D → Bool) (f : D → Bit) :=
  ∀ g, Probe G M g → ∑ x, f x * g x = 0

end Pairing

end Xinghan.Plane
