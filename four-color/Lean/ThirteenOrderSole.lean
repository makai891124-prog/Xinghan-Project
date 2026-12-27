import ThirteenOrderPrior

/-! 控制分量只有一条边时，十时刻记录不需要接触面数上界。 -/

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

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

structure StarRun.Sole (run : StarRun P Q R j p₀ q₀) (u z : V) : Prop where
  edge : (cut G v).edge u z
  only : ∀ a, P.onBit j a ↔ a = u ∨ a = z
  left : run.blue u
  right : run.flip.blue z

theorem StarRun.Sole.swap (h : run.Sole u z) : run.flip.Sole z u :=
  ⟨(cut G v).symm h.edge,fun _ => (h.only _).trans or_comm,h.right,h.left⟩

theorem StarRun.sole_of_pair (t : StarRun P Q R j p₀ q₀)
    (ne : u ≠ z) (only : ∀ a, P.onBit j a ↔ a = u ∨ a = z) :
    t.Sole u z ∨ t.Sole z u := by
  have a := (only u).mpr (.inl rfl)
  have b := (only z).mpr (.inr rfl)
  have e := P.two_adjacent a b ne fun i => (only i).mp
  rcases t.blue_half a with h|h
  · exact .inl ⟨e,only,h,t.blue_step h b e⟩
  exact .inr ⟨(cut G v).symm e,fun _ => (only _).trans or_comm,t.flip.blue_step h b e,h⟩

theorem StarRun.Sole.lock (h : run.Sole u z) (rim : RimLaw (cut G v).edge x) :
    (Q.frame u).rootD ∧ ∀ η, P.beat (run.ι η) u := by
  obtain ⟨a,b,d,ab,bd,da,stop⟩ := P.locate_contact Q run.bad run.go run.cut_pair rim
  have recs := P.ended_trace Q run.bad run.go run.cut_pair ab bd da stop
  have m := stop.1.1
  have du : d = u := by
    rcases (h.only d).mp stop.2 with e|rfl
    · exact e
    have q : run.blue d := ⟨stop.2,((P.row_marked run.cut_pair stop.2).elim
      (fun k => k.1) (fun k => (k.1.2 m.1).elim))⟩
    exact (run.blue_exclusive q h.right).elim
  subst d
  exact ⟨m.2,fun η => (recs η).1⟩

end Xinghan.Joint
