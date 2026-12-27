import ThirteenInnerEvery

/-! 只读一个物理点。大块直接读，另两块先走五步再读。 -/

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


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


theorem Trio.alternates (h : Trio P Q R) (y : P.starFork Q R fs)
    (d : V → Color) (r : P.legal d) :
    mask (P.send d) = mask c ↔ mask d ≠ mask c := by
  obtain ⟨fork,a,j,b,t,_,_,_,spec,_⟩ := y
  obtain ⟨_,_,l,z,_⟩ := fork.1
  have early (m : mask d = mask c) : mask (P.send d) ≠ mask c := by
    obtain ⟨σ,rfl⟩ := P.space_code (P.space_spec.mpr ⟨r,m⟩)
    by_cases k : σ j = b
    · exact fun p => h.left (p.symm.trans ((spec σ).1.mpr k))
    exact fun p => h.right (p.symm.trans ((spec σ).2.1.mpr k))
  refine ⟨fun e m => early m e,?_⟩
  intro n
  rcases (h.covers d r).resolve_left n with q|u
  · obtain ⟨η,rfl⟩ := Q.space_code (Q.space_spec.mpr
      ⟨⟨r.1,fun w m => (r.2 w m).trans (h.ab w m).symm⟩,q⟩)
    obtain ⟨σ,k⟩ := (l η).2
    exact (congrArg mask k).trans (P.space_spec.mp (P.start_mem σ)).2
  obtain ⟨η,rfl⟩ := R.space_code (R.space_spec.mpr
    ⟨⟨r.1,fun w m => (r.2 w m).trans (h.ac w m).symm⟩,u⟩)
  obtain ⟨σ,k⟩ := (z η).2
  exact (congrArg mask k).trans (P.space_spec.mp (P.start_mem σ)).2

noncomputable def Panel.fourPhase (P : Panel G v x l f c) (a : V) (d : V → Color) : Nat :=
  if mask d = mask c then (if d a = f B then 0 else 2)
  else if P.send d a = f B then 3 else 1

theorem Panel.phase_lt (P : Panel G v x l f c) (a : V) (d : V → Color) :
    P.fourPhase a d < 4 := by unfold fourPhase; grind only

theorem Trio.phase_advance (h : Trio P Q R) (y : P.starFork Q R fs)
    (u : P.allFlip k) (on : P.onBit k a) (bc : (P.frame a).bc)
    (d : V → Color) (r : P.legal d) :
    P.fourPhase a (P.send d) = (P.fourPhase a d + 1) % 4 := by
  have step := h.alternates y d r
  by_cases m : mask d = mask c
  · obtain ⟨σ,rfl⟩ := P.space_code (P.space_spec.mpr ⟨r,m⟩)
    have obs : P.send (P.send (P.start σ)) a = f B ↔ P.start σ a ≠ f B :=
      (P.flip_site u on bc σ).1
    have no := mt step.mp (not_not.mpr m)
    simp only [Panel.fourPhase,no,m,ite_false,ite_true,obs]
    grind only
  simp only [Panel.fourPhase,step.mpr m,m,ite_true,ite_false]
  grind only
end Xinghan.Joint
