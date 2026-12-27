import ThirteenSupportRoute

/-! 任意可见的跨组实边都必须在原表中出现。 -/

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


theorem Panel.cross_on_table (P : Panel G v x l f c) (t : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs)
    (m : Seen fs a) (n : Seen fs b) (e : (cut G v).edge a b)
    (opp : mask c a ≠ mask c b) : Support.touches fs a b := by
  let σ : Bits G v x l c := fun _ => false
  have key {a b : V} (m : Seen fs a) (n : Seen fs b) (e : (cut G v).edge a b)
      (da : mask c a ≠ (f B).1) (db : mask c b = (f B).1) : Support.touches fs a b := by
    have h (k i : Bool) (u : P.start σ a = f (outerInk i)) (z : P.start σ b = f (innerInk k i)) :=
      P.junction_face (σ := σ) (k := k) (r₀ := i) t mini m n
        (P.axis_outer σ k i u) (P.axis_inner σ k i z) e
    rcases P.ad_two da σ with ha|ha <;> rcases P.bc_two db σ with hb|hb
    · exact h false false ha hb
    · exact h true false ha hb
    · exact h true true ha hb
    exact h false true ha hb
  by_cases p : mask c b = (f B).1
  · exact key m n e (fun h => opp (h.trans p.symm)) p
  have q : mask c a = (f B).1 := (Bool.eq_not_of_ne opp).trans
    (by rw [Bool.eq_not_of_ne p,Bool.not_not])
  exact touched_flip (key n m ((cut G v).symm e) p q)

theorem Panel.jump.visible (h : P.jump j σ τ k k' a b)
    (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (same : P.sameClasses j σ τ)
    (m : Seen fs a) (n : Seen fs b) :
    P.splice j τ k' (P.axis τ k' a) (Seen fs) a b := by
  have q := h.1.outer out τ k'
  have l := Panel.bank.end_color h.2.2.1 h.2.1 out
  have g := ((same _ _ h.2.1 h.1).mp (l.trans (h.1.outer out σ k).symm)).trans q
  exact (h.by_classes t out same).2 _ (P.port_path t mini m n k' q g)

end Xinghan.Joint
