import ThirteenSplitCut

/-! 旧层发生一次断开，就能从旧行同色端点中取到一对永不外接的点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.jump.permanent (h : P.jump j σ τ k k' a b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (out : P.outBC j)
    (ma : P.liveGate j fs a) (mb : P.liveGate j fs b) :
    ∃ x y, P.bloc j fs σ (P.axis σ k a) x ∧ P.bloc j fs σ (P.axis σ k a) y ∧
      x ≠ y ∧ P.barred j x y := by
  obtain ⟨ρ,k₀,r,q⟩ := h.normalize fill t out
  let i := P.axis ρ k₀ a
  let l := P.axis σ k a
  have v := h.1.outer out ρ k₀
  have p := h.1.outer out σ k
  have m : P.bloc j fs ρ i a := ⟨ma,v⟩
  have g : P.start σ b = P.start σ a := (Panel.bank.end_color h.2.2.1 h.2.1 out).trans p.symm
  have n : P.bloc j fs ρ i b := ⟨mb,((q _ _ h.2.1 h.1).mp g).trans v⟩
  have move {z} (w : P.bloc j fs ρ i z) : P.bloc j fs σ l z :=
    ⟨w.1,((q _ _ (w.1.gate mini out).1 h.1).mpr (w.2.trans v.symm)).trans p⟩
  obtain ⟨x,y,u,w,z,j,_,no⟩ := m.separated n mini fill t out r.2.2.2
  exact ⟨x,y,move u,move w,fun e => j (e ▸ z),no⟩

theorem Panel.bloc.stays (p : P.bloc j fs σ r₀ a) (q : P.bloc j fs σ r₀ b)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (any : ∀ x y, P.bloc j fs σ r₀ x → P.bloc j fs σ r₀ y → x ≠ y → ¬P.barred j x y)
    (τ : Bits G v x l c) (k' : Bool) : P.bank j τ k' a b := by
  apply Classical.byContradiction
  intro n
  have w : P.bank j σ false a b := by
    apply Classical.byContradiction
    intro g
    obtain ⟨x,y,u,v,h,z,_,no⟩ := p.separated q mini fill t o g
    exact any _ _ u v (fun e => z (e ▸ h)) no
  have h : P.jump j σ τ false k' a b := ⟨(p.1.gate mini o).1,(q.1.gate mini o).1,w,n⟩
  obtain ⟨x,y,u,v,e,r⟩ := h.permanent mini fill t o p.1 q.1
  rw [P.axis_outer σ false r₀ p.2] at u v
  exact any x y u v e r
end Xinghan.Joint
