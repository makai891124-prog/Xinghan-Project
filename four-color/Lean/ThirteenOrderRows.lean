import ThirteenOrderSole

/-! 出发的单翻与返回的单翻分开取行，始终保持相同的两点。 -/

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

theorem StarRun.Sole.start_pair (h : run.Sole u z)
    (rim : RimLaw (cut G v).edge x) (m : σ j = p₀) : P.onlyEdge σ (toggleAt j σ) u z := by
  obtain ⟨η,hη⟩ := (run.h _).mp m
  have other := flip_label run.ne m
  obtain ⟨ξ,hξ⟩ := (run.h' _).mp other
  have a := ((h.lock rim).2 η).1
  have b := ((h.swap.lock rim).2 ξ).1
  have bit : ∀ w, P.start σ w ≠ P.start (toggleAt j σ) w ↔ w = u ∨ w = z :=
    fun w => (P.flip_at_tag σ j w).trans (h.only w)
  have change {y} (hy : P.onBit j y) {δ ρ} (n : P.start δ y ≠ P.start ρ y)
      (k : P.start δ y = f B) : P.start ρ y = f C :=
    (P.bc_two (P.frame_bc.mp (run.out _ hy).1) ρ).resolve_left fun g => n (k.trans g.symm)
  have d : P.start σ u = f B := by rw [←hη]; exact a
  have e : P.start (toggleAt j σ) z = f B := by rw [←hξ]; exact b
  exact ⟨d,change h.right.1 ((bit z).mpr (.inr rfl)).symm e,
    change h.left.1 ((bit u).mpr (.inl rfl)) d,e,bit⟩

theorem StarRun.Sole.forward (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (η : Bits G v x l c') : ∃ ξ, P.onlyEdge (run.ι η) (run.ι' ξ) u z := by
  have m := (run.h _).mpr ⟨η,rfl⟩
  obtain ⟨ξ,n⟩ := (run.h' _).mp (flip_label run.ne m)
  exact ⟨ξ,by rw [n]; exact h.start_pair rim m⟩

theorem StarRun.Sole.backward (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (η : Bits G v x l c') : ∃ ξ, P.onlyEdge (run.κ' ξ) (run.κ η) u z := by
  have m := (run.k _).mpr ⟨η,rfl⟩
  obtain ⟨ξ,n⟩ := (run.k' _).mp (flip_label run.ne.symm m)
  exact ⟨ξ,by rw [n]; exact P.only_reverse (h.swap.start_pair rim m)⟩

end Xinghan.Joint
