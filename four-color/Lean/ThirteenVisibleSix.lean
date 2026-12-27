import ThirteenVisibleSpread

/-! 对每一行，正反抵消后仍留下三处 A 和三处 D。 -/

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


def Panel.threeOf (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (σ : Bits G v x l c) (L : Ink) :=
  ∃ a b z, [a,b,z].Nodup ∧ ∀ i ∈ [a,b,z], P.liveGate j fs i ∧ P.start σ i = f L

def Panel.activeSix (P : Panel G v x l f c) (j : K G v x l c) (fs : List (Face V))
    (σ : Bits G v x l c) :=
  P.threeOf j fs σ A ∧ P.threeOf j fs σ D

theorem Panel.current.opposite (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j)
    (h : P.current j fs a b ≠ 0) (σ : Bits G v x l c) :
    P.liveGate j fs b ∧ P.start σ a ≠ P.start σ b ∧
      (P.start σ b = f A ∨ P.start σ b = f D) := by
  obtain ⟨e,_,m⟩ := Panel.current.near mini out h
  exact ⟨⟨_,Panel.current.turn_back h⟩,(valid (pin := lanePin x l) P.proper σ).1 _ _ e,
    P.ad_two (m.1.ad out) σ⟩

theorem Panel.activeThree.six (h : P.activeThree j fs σ)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) : P.activeSix j fs σ := by
  obtain ⟨a,b,z,p,q,r,ab,za,zb,u,v⟩ := h
  obtain ⟨d,e,de,ad,ae⟩ := p.two mini.1
  obtain ⟨i,w,k,wd,we,iw⟩ := Panel.liveGate.spread mini out q r ab za.symm zb.symm ad ae de
  obtain ⟨pd,nd,cd⟩ := Panel.current.opposite mini out ad σ
  obtain ⟨pe,ne,ce⟩ := Panel.current.opposite mini out ae σ
  obtain ⟨pw,nw,cw⟩ := Panel.current.opposite mini out iw σ
  have ai : P.start σ a = P.start σ i := by grind only
  have src (L : Ink) (m : P.start σ a = f L) : P.threeOf j fs σ L := by
    refine ⟨a,b,z,by simp [ab,za.symm,zb.symm],?_⟩
    intro x y
    simp only [List.mem_cons,List.not_mem_nil] at y
    grind only
  have ca₀ := P.ad_two ((p.gate mini out).1.ad out) σ
  have dst (L : Ink) (m : P.start σ d = f L) : P.threeOf j fs σ L := by
    refine ⟨d,e,w,by simp [de,wd.symm,we.symm],?_⟩
    intro x y
    simp only [List.mem_cons,List.not_mem_nil] at y
    grind only
  rcases ca₀ with ca|ca
  · exact ⟨src A ca,dst D (by grind only)⟩
  exact ⟨dst A (by grind only),src D ca⟩

end Xinghan.Joint
