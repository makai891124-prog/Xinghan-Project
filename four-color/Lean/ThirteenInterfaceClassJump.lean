import ThirteenInterfaceInner

/-! 对齐同色类后，分裂仍然强制第三个真实交接点。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.jump.by_classes (h : P.jump j σ τ k k' a b)
    (t : P.tightRows) (out : P.outBC j) (same : P.sameClasses j σ τ) :
    let i := P.axis τ k' a
    P.follows τ k' i (fun _ => True) a b ∧
    ∀ R, P.follows τ k' i R a b → P.splice j τ k' i R a b := by
  let r := P.axis σ k a
  let i := P.axis τ k' a
  have p := h.1.outer out σ k
  have q := h.1.outer out τ k'
  have l := Panel.bank.end_color h.2.2.1 h.2.1 out
  have g := ((same _ _ h.2.1 h.1).mp (l.trans p.symm)).trans q
  refine ⟨P.paths_exist t h.1 h.2.1 q g k',?_⟩
  intro R path
  obtain ⟨ρ,off,inside⟩ := P.match_inner out σ τ k k' r i
  have ok := (P.joined_forest t τ).2.2.1
  have y := (P.joined_forest t ρ).2.2.2.2
  have ne : f (innerInk k' i) ≠ f (outerInk i) :=
    fun z => P.layer_shift k' i (congrArg Prod.fst z)
  apply meet_third (h.gates t out).1 ok ne path
    (fun v => h.2.2.2 (P.bank_of_two q v)) (fun _ => P.off_outer out)
  apply interior_impossible (h.gates t out).1 y ok (P.layer_shift k r).symm
    ((off _ h.1.1).trans p) q _ inside
  · rintro d col ⟨u,on,e⟩
    have m : P.nearJ j d := ⟨P.off_outer out col,u,on,P.on_real on e⟩
    exact (off _ m.1).trans (((same _ _ m h.1).mpr (col.trans q.symm)).trans p)
  exact Fixed.stay_inside (h.2.2.1.two p) fun d w =>
    ⟨w.ends.1,by unfold Two; rw [off _ w.ends.1]; exact w.ends.2⟩

theorem Panel.jump.class_wide (h : P.jump j σ τ k k' a b) (t : P.tightRows)
    (out : P.outBC j) (same : P.sameClasses j σ τ) : ¬P.narrowGates j σ := by
  obtain ⟨n,r,s⟩ := h.gates t out
  obtain ⟨p,g⟩ := h.by_classes t out same
  obtain ⟨d,x,y,_,q,e⟩ := (g _ p).gate out
  have f := (h.1.outer out σ k).trans (Panel.bank.end_color h.2.2.1 h.2.1 out).symm
  have j := (same _ _ h.1 q.1).mpr ((h.1.outer out τ k').trans e.symm)
  exact fun v => (v _ _ _ r s q f j).elim n (fun t => t.elim x y)
end Xinghan.Joint
