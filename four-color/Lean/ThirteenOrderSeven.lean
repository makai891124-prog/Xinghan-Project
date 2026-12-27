import ThirteenOrderAcross

/-! 将第七帧读数接回前一帧的两根，补上控制边另一端由 B 返回的情形。 -/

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

theorem seven_cyan {a b : Ink} {h q : Prop} (g : Roles.Step a b h)
    (k : Roles.Step b D q) (n : a ≠ C) : (a = A ↔ ¬q) ∧ (a = B ↔ q) := by
  have c : a = B ↔ b = C := by
    refine ⟨?_,fun k => Roles.before_c (k ▸ g)⟩
    rintro rfl
    exact Roles.passive g (by decide) (by decide)
  by_cases m : q
  · have hb := ((Roles.touched k m).resolve_left fun x => nomatch x.2).1
    simp [c.mpr hb,m]
  have z : D = Shadow.rev b := by simpa [Roles.Step,m] using k
  have ba : b = A := by
    have r := congrArg Shadow.tau z
    rw [Shadow.tau_rev] at r
    exact r.symm
  rw [ba] at g
  have r : a = A := by
    by_cases y : h
    · exact ((Roles.touched g y).resolve_right fun u => nomatch u.2).1
    have e : A = Shadow.rev a := by simpa [Roles.Step,y] using g
    have v₀ := congrArg Shadow.tau e
    rw [Shadow.tau_rev] at v₀
    exact (n v₀.symm).elim
  simp [r,m]

variable {η : Bits G v x l c'}

theorem Panel.c_seven (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : Q.live η) (close : Q.half η = P.start σ) (mem : u ∈ l)
    (color : P.backOne σ u = f B) (off : Q.history η u 2 ≠ C) :
    (Q.history η u 2 = A ↔ ¬Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) u) ∧
    (Q.history η u 2 = B ↔ Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) u) := by
  have eq := P.prior_time Q h close mem
  rw [color] at eq
  have v₀ := congrArg Shadow.tau (P.chart.separate eq)
  rw [Shadow.tau_rev] at v₀
  have new : Q.history η u 4 = D := v₀.symm
  have z := valid (pin := lanePin x l) Q.proper η
  have ch := Twin.chart_of_same Q.chart z.2.1
  have st (n : Nat) (k : n < 5) := Fixed.role5_step Q.wheel z.1 ch h.1 u n k
  have one : Roles.Step (Q.history η u 2) (Q.history η u 3)
      (Fixed.runHit G v x f (Q.start η) 2 u) := st 2 (by decide)
  have two : Roles.Step (Q.history η u 3) (Q.history η u 4)
      (Fixed.runHit G v x f (Q.start η) 3 u) := st 3 (by decide)
  rw [new] at two
  rw [← P.before_last_hit Q h close]
  exact seven_cyan one two off

end Xinghan.Joint
