import ThirteenVisibleHub

/-! 三处非零边端点至少有三个不同的对端。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.liveGate.two (h : P.liveGate j fs a)
    (surf : Surface (cut G v).edge x fs) :
    ∃ d e, d ≠ e ∧ P.current j fs a d ≠ 0 ∧ P.current j fs a e ≠ 0 := by
  obtain ⟨d,p⟩ := h
  obtain ⟨e,n,q⟩ := another_edge surf (P.control_off j) p
  exact ⟨d,e,n.symm,p,q⟩

theorem Panel.liveGate.spread (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j)
    (q : P.liveGate j fs b) (r : P.liveGate j fs z)
    (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z)
    (ad : P.current j fs a d ≠ 0) (ae : P.current j fs a e ≠ 0) (de : d ≠ e) :
    ∃ i w, (i = b ∨ i = z) ∧ w ≠ d ∧ w ≠ e ∧ P.current j fs i w ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have both {i} (c : P.liveGate j fs i) (h : i = b ∨ i = z) :
      (cut G v).edge d i ∧ (cut G v).edge e i := by
    obtain ⟨u,w,n,l,k⟩ := c.two mini.1
    have h₁ : u = d ∨ u = e :=
      or_iff_not_imp_left.mpr fun v => Classical.byContradiction fun m => no ⟨i,u,h,v,m,l⟩
    have h₂ : w = d ∨ w = e :=
      or_iff_not_imp_left.mpr fun v => Classical.byContradiction fun m => no ⟨i,w,h,v,m,k⟩
    have a₀ := (cut G v).symm (Panel.current.near mini out l).1
    have b₀ := (cut G v).symm (Panel.current.near mini out k).1
    grind only
  obtain ⟨da,dp,dm⟩ := Panel.current.near mini out ad
  obtain ⟨ea,_,em⟩ := Panel.current.near mini out ae
  obtain ⟨db,eb⟩ := both q (.inl rfl)
  obtain ⟨dz,ez⟩ := both r (.inr rfl)
  exact P.no_triple dp.1 (q.gate mini out).1 (r.gate mini out).1 ab az bz
    dm.1.1 em.1.1 de ((cut G v).symm da) db dz ((cut G v).symm ea) eb ez

end Xinghan.Joint
