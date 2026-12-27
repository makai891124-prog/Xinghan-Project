import ThirteenStreamOpposite

/-! 控制边以外的真实邻边必有 A、D 两端，两份面表的实际切口只在共同邻点。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

theorem StarRun.Sole.interior (h : run.Sole u z) (i : Seat) : x i ≠ u := by
  intro e
  have k := h.left.1
  rw [←e] at k
  unfold Panel.onBit at k
  rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨i,rfl⟩)] at k
  cases k

theorem StarRun.Sole.outer (h : run.Sole u z) (e : (cut G v).edge u a) (n : a ≠ z) :
    (P.frame a).ad ∧ ¬P.rSide a := by
  apply (P.adjacent_row run.out h.left.1 e).resolve_left
  intro i
  have r := ((h.only a).mp i).resolve_right n
  subst a
  exact (cut G v).irr _ e

theorem StarRun.Sole.ink (h : run.Sole u z) (e : (cut G v).edge u a) (n : a ≠ z)
    (σ : Bits G v x l c) : P.start σ a = f A ∨ P.start σ a = f D :=
  P.ad_two (P.frame_ad.mp (h.outer e n).1) σ

theorem StarRun.Sole.only_common (h : run.Sole u z)
    (surf : Surface (cut G v).edge x fs) (σ : Bits G v x l c) :
    anchorsOnly (P.mark σ u) (P.mark σ z) (shore fs u z) := by
  intro K r
  apply shore_single surf h.interior
  intro a ua za
  rcases h.ink ua (by rintro rfl; exact (cut G v).irr _ za) σ with q|q
  · exact r false a ⟨ua,q⟩ ⟨za,q⟩
  exact r true a ⟨ua,q⟩ ⟨za,q⟩

theorem shore_edge (surf : Surface (cut G v).edge x fs) (m : (a,b) ∈ shore fs u z) :
    (cut G v).edge u a ∧ (cut G v).edge u b ∧ (cut G v).edge a b ∧ a ≠ z ∧ b ≠ z := by
  obtain ⟨r,x,y⟩ := mem_shore.mp m
  obtain ⟨ua,ab,bu⟩ := edges_of_cyclic surf r
  exact ⟨ua,(cut G v).symm bu,ab,x,y⟩

theorem counted_edge (surf : Surface (cut G v).edge x fs)
    (m : active (shore fs u z) a b) :
    (cut G v).edge u a ∧ (cut G v).edge u b ∧ (cut G v).edge a b ∧ a ≠ z ∧ b ≠ z := by
  rcases net_mem m with k|k
  · exact shore_edge surf k
  obtain ⟨ub,ua,ba,p,q⟩ := shore_edge surf k
  exact ⟨ua,ub,(cut G v).symm ba,q,p⟩

end Xinghan.Joint
