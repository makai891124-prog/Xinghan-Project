import ThirteenPorts

/-! 将四列的取值送到同一张三角面。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}
variable {I J H L : Type}
variable {φ : I → Bits G v x l c} {ψ : J → Bits G v x l c}
variable {χ : H → Bits G v x l c'} {ζ : L → Bits G v x l c'}

variable [Nonempty I] [Nonempty J] [Nonempty H] [Nonempty L]

theorem Panel.pass_next (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c)
    (χ : H → Bits G v x l c') (ζ : L → Bits G v x l c')
    (e : (cut G v).edge a b)
    (fo : Frame.exclude (P.part φ a) (Q.lastPart ζ a) (P.part φ b) (Q.lastPart ζ b))
    (ba : Frame.exclude (Q.part χ a) (P.lastPart ψ a) (Q.part χ b) (P.lastPart ψ b)) :
    (P.meetAt Q φ ψ χ ζ a).next (P.meetAt Q φ ψ χ ζ b) := by
  obtain ⟨_,_,a₁,a₂,_⟩ := P.port_out φ ψ a
  obtain ⟨_,_,b₁,b₂,_⟩ := P.port_out φ ψ b
  obtain ⟨_,_,c₁,c₂,_⟩ := P.port_in φ ψ a
  obtain ⟨_,_,d₁,d₂,_⟩ := P.port_in φ ψ b
  obtain ⟨_,_,u₁,u₂,_⟩ := Q.port_out χ ζ a
  obtain ⟨_,_,v₁,v₂,_⟩ := Q.port_out χ ζ b
  obtain ⟨_,_,w₁,w₂,_⟩ := Q.port_in χ ζ a
  obtain ⟨_,_,z₁,z₂,_⟩ := Q.port_in χ ζ b
  refine ⟨P.port_link φ ψ e,Q.port_link χ ζ e,?_⟩
  simp only [meetAt,a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂,u₁,u₂,v₁,v₂,w₁,w₂,z₁,z₂]
  exact ⟨fo.1,fo.2,ba⟩

theorem Panel.pass_step (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.fourColumns Q φ ψ χ ζ) (dom : P.dominates Q φ ψ χ ζ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.meetAt Q φ ψ χ ζ a).step (P.meetAt Q φ ψ χ ζ b) (P.meetAt Q φ ψ χ ζ d) := by
  have fo := P.first_leg Q h.1 h.2.1 ab bd da
  have ba := Q.first_leg P h.2.2.1 h.2.2.2 ab bd da
  simp only [ViewPair.leg,ViewPair.witness,readPair] at fo ba
  obtain ⟨a₁,a₂,_⟩ := P.port_out φ ψ a
  obtain ⟨a₃,a₄,_⟩ := P.port_in φ ψ a
  obtain ⟨p₁,p₂,_⟩ := Q.port_out χ ζ a
  obtain ⟨p₃,p₄,_⟩ := Q.port_in χ ζ a
  refine ⟨?_,P.pass_next Q φ ψ χ ζ ab fo.2.1 ba.2.1,
    P.pass_next Q φ ψ χ ζ ((cut G v).symm ab) fo.2.2.1 ba.2.2.1,?_⟩
  · obtain ⟨α,β⟩ := dom _ (P.finite.2 _ _ ab).1
    refine ⟨P.port_overlap (.inl α),Q.port_overlap (.inr β),α,β,?_⟩
    simp only [meetAt,a₁,a₂,a₃,a₄,p₁,p₂,p₃,p₄]
    exact ⟨fo.1.1,fo.1.2,ba.1⟩
  obtain ⟨b₁,_,_⟩ := P.port_out φ ψ b
  obtain ⟨b₂,_,_⟩ := P.port_in φ ψ b
  obtain ⟨q₁,_,_⟩ := Q.port_out χ ζ b
  obtain ⟨q₂,_,_⟩ := Q.port_in χ ζ b
  obtain ⟨d₁,d₂,_⟩ := P.port_out φ ψ d
  obtain ⟨d₃,d₄,_⟩ := P.port_in φ ψ d
  obtain ⟨r₁,r₂,_⟩ := Q.port_out χ ζ d
  obtain ⟨r₃,r₄,_⟩ := Q.port_in χ ζ d
  simp only [Passage.third,meetAt,a₁,a₃,p₁,p₃,b₁,b₂,q₁,q₂,d₁,d₂,d₃,d₄,r₁,r₂,r₃,r₄]
  exact ⟨fo.2.2.2,ba.2.2.2⟩

theorem Panel.pass_triangle (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.fourColumns Q φ ψ χ ζ) (dom : P.dominates Q φ ψ χ ζ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.meetAt Q φ ψ χ ζ a).triangle (P.meetAt Q φ ψ χ ζ b) (P.meetAt Q φ ψ χ ζ d) :=
  ⟨P.pass_step Q h dom ab bd da,P.pass_step Q h dom bd da ab,P.pass_step Q h dom da ab bd,
    P.port_mixed φ ψ ab bd da,Q.port_mixed χ ζ ab bd da⟩

end Xinghan.Joint
