import ThirteenSupportBorder

/-! 补面没有添加任何可见顶点。除接根边外，辅助表的每条边在原表已有出现。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.cap_seen (P : Panel G v x l f c) (m : Surface (cut G v).edge x fs) :
    Seen (cap x fs) a ↔ Seen fs a := by
  constructor
  · intro z
    obtain ⟨i,t₀,h⟩ := part_of_seen z
    rcases List.mem_cons.mp t₀ with rfl|g
    · simp only [has] at h
      rcases h with rfl|rfl|rfl <;> exact see_seat P.wheel m _
    exact seen_of_part g h
  intro z
  obtain ⟨i,t₀,h⟩ := part_of_seen z
  exact seen_of_part (List.mem_cons_of_mem _ t₀) h

theorem Panel.cap_real (P : Panel G v x l f c) (m : Surface (cut G v).edge x fs)
    (t₀ : P.tightRows) (e : (cut G v).edge a b) (p₀ : Support.touches (cap x fs) a b) :
    Support.touches fs a b := by
  obtain ⟨t',l,g⟩ := p₀
  rcases List.mem_cons.mp l with rfl|u
  · have h := P.no_ps t₀
    have k := (cut G v).symm e
    have ps : (a,b) = (x p,x t) ∨ (a,b) = (x t,x p) ∨
        (a,b) = (x t,x s) ∨ (a,b) = (x s,x t) := by
      simp only [uses,sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at g ⊢
      grind only
    have tp := rim_live P.wheel m (x := x t) (y := x p) (by simp [border])
    have st := rim_live P.wheel m (x := x s) (y := x t) (by simp [border])
    simp only [Prod.mk.injEq] at ps
    rcases ps with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact touched_flip tp
    · exact tp
    · exact touched_flip st
    exact st
  exact ⟨_,u,g⟩

theorem Panel.aux_edge (P : Panel G v x l f c) (m : Surface (cut G v).edge x fs)
    {a b : V} (h : (a,b) ∈ rim4 x) :
    (Support.support (joinedGraph G v x) (cap x fs)).edge a b := by
  obtain ⟨t,u,g⟩ := rim4_live P.wheel m h
  exact ⟨used_real (P.cap_ok m) u g,_,u,g⟩
end Xinghan.Joint
