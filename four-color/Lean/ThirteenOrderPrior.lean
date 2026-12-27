import ThirteenOrderSeven

/-! 返回行控制第七帧。把 D 邻点与另一端的同读转化为反向面板的例外。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


open Crossing
variable {S : List (V → Color)}

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'}

def Panel.priorWay (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :=
  Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) a

theorem Panel.prior_reverse (P : Panel G v x l f c) (h : P.live δ)
    {ρ : P.revBits δ} (m : (P.reversePanel h).start ρ = P.backOne σ) :
    (P.reversePanel h).acWay ρ ((x ∘ mirrorSeat) p) a ↔ P.priorWay σ a := by
  unfold acWay
  rw [m]
  rfl

theorem Panel.prior_pair (P : Panel G v x l f c)
    (h : P.live δ) (e : P.onlyEdge τ σ u z) (hu : ¬P.rSide u) (hz : ¬P.rSide z)
    {ρ π : P.revBits δ} (m : (P.reversePanel h).start ρ = P.backOne σ)
    (n : (P.reversePanel h).start π = P.backOne τ) :
    (P.reversePanel h).onlyEdge ρ π u z := by
  obtain ⟨a,b,c,d,k⟩ := P.back_one_pair e hu hz
  unfold onlyEdge
  rw [m,n]
  exact ⟨c,d,a,b,fun w => (ne_comm.trans (k w))⟩

theorem Panel.seven_same (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.live δ) {ρ : P.revBits δ} (m : (P.reversePanel h).start ρ = P.backOne σ)
    (go : Q.live η) (close : Q.half η = P.start σ)
    (e : (cut G v).edge u z) (color : P.backOne σ z = f B) (off : ¬P.rSide d)
    (p : P.constant_neighbor u d D) (a₀ : Q.history η d 2 ≠ C) (b₀ : Q.history η z 2 ≠ C) :
    (P.reversePanel h).unlikeRoot ρ u z d ↔ Q.history η d 2 = Q.history η z 2 := by
  obtain ⟨i,j⟩ := P.read_seven Q go close (P.finite.2 _ _ p.1).1 off (p.2 σ) a₀
  obtain ⟨k,n⟩ := P.c_seven Q go close (P.finite.2 _ _ e).2 color b₀
  have r : (P.reversePanel h).outerSpoke ρ u A d :=
    ⟨(cut G v).symm p.1,(congrFun m d).trans ((P.back_one_out σ off).trans (p.2 σ))⟩
  rw [unlikeRoot,and_iff_right r,P.prior_reverse h m,P.prior_reverse h m]
  unfold priorWay
  grind only

end Xinghan.Joint
