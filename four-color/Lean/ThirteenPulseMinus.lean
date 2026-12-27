import ThirteenPulseOther

/-! 两次均无 A 必有负的双负号净次数。保留端点并利用余边。 -/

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

open Pulse

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

theorem StarRun.Sole.no_a_negative (h : run.Sole u z)
    (surf : Surface (cut G v).edge x fs) (k : ¬run.hasA z) :
    ∃ n, n < 0 ∧ run.hitCount fs u z false false n := by
  have zero := at_zero surf h.interior
  let η : Bits G v x l c' := fun _ => false
  rcases h.no_a_rates surf k with g|g
  · obtain ⟨a,d,⟨m,b,n,f₀⟩,no,e⟩ := Pulse.enter zero g
    have p := h.aa_end surf f₀ m n
    have q := h.dc_hit surf k (Int.ne_of_lt e) m p no
    have s := p.hit (z := z) ⟨η,h.first_else (fun t => k (.inl t)) η⟩
    exact ⟨_,e,a,d,s,q,h.outer_flow fs s.1 q.1⟩
  obtain ⟨a,d,⟨n,b,m,f₀⟩,no,e⟩ := Pulse.leave zero g
  have f₁ := reverse_flow f₀
  have q := h.da_end surf f₁ m n
  have p := h.ab_hit surf k (reverse_flow (Int.ne_of_lt e)) n q no
  have s := q.hit (z := z) ⟨η,h.last_else (surface_rim surf) (fun t => k (.inr t)) η⟩
  exact ⟨_,e,a,d,p,s,h.outer_flow fs p.1 s.1⟩

end Xinghan.Joint
