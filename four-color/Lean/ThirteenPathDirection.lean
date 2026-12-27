import ThirteenPathForce

/-! 穿过同一条自由 BC 边时，大块中的相邻 AD 点必须读固定的出发色。 -/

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

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

theorem AdRun.fixed_side (run : AdRun P Q j p₀ q₀)
    (r : ∀ η, (P.snap (run.ι η) b).d) :
    P.focus j b ∨ P.inward j b := by
  have ad := (P.snap_ad (run.ι (fun _ => false)) b).mp (.inr (r _))
  rcases P.inside_split j ad with u|z|⟨_,_,off,free⟩
  · exact .inl u.1
  · exact .inr z.1
  have a : (P.part run.ι b).a := by rw [P.row_off run.h off]; exact free.1
  obtain ⟨η,h⟩ := a
  exact ((P.snap_single _ _).2.1 ⟨(P.snap_read _ _).1.mpr h,r η⟩).elim

theorem AdRun.return_side (run : AdRun P Q j p₀ q₀)
    (r : ∀ η, (P.snap (run.κ η) b).prevC) :
    P.focus j b ∨ P.inward j b := by
  have z := r (fun _ => false)
  have ad := (P.snap_ad (run.κ (fun _ => false)) b).mp
    (z.imp And.left And.left)
  rcases P.inside_split j ad with u|t|⟨_,_,off,free⟩
  · exact .inl u.1
  · exact .inr t.1
  have d : (P.part run.κ b).d := by rw [P.row_off run.k off]; exact free.2
  obtain ⟨η,h⟩ := d
  have no : ¬(P.snap (run.κ η) b).root := fun t => t.1.2.2 free
  have a := ((r η).resolve_right (fun t => no t.2)).1
  exact ((P.snap_single _ _).2.1 ⟨a,(P.snap_read _ _).2.2.2.mpr h⟩).elim

theorem AdRun.focus_A (run : AdRun P Q j p₀ q₀)
    (h : P.focus j b) (η : Bits G v x l c') (r : (P.snap (run.κ η) b).prevC) :
    (P.snap (run.ι η) b).a := by
  rw [run.focus_snap h]
  exact (r.resolve_right (fun t => (P.focus_no_root run.relation h).2 t.2.1)).1

include line

theorem AdLine.neighbor_ad (h : Q.mStep m a b) (bc : (P.frame a).bc) :
    P.focus j b ∨ P.inward j b := by
  rcases bc with r|r
  · exact run.fixed_side (line.force_D h r)
  exact run.return_side (line.force_prev h r)

theorem AdLine.mobile_inside (h : Q.mStep m a b) (bc : (P.frame a).mobileBC) :
    P.inward j b := by
  refine (run.fixed_side (line.force_D h bc.1)).resolve_left (fun f₀ => ?_)
  let z : Bits G v x l c' := fun _ => false
  exact (P.snap_single _ _).2.1
    ⟨run.focus_A f₀ z (line.force_prev h bc.2 z),line.force_D h bc.1 z⟩
end Xinghan.Joint
