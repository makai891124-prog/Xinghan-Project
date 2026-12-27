import ThirteenReverseTime

/-! 把 D 邻点的第七帧翻译成反向读数的 AC 接根。 -/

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

variable {S : List (V → Color)}


variable {η : Bits G v x l c'}

theorem Panel.before_last_hit (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : Q.live η) (close : Q.half η = P.start σ) :
    Fixed.runHit G v x f (Q.start η) 3 u ↔
    Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) u := by
  constructor
  · intro hit
    refine Fixed.stay_inside hit ?_
    intro a path
    have m : a ∈ l := by
      cases path with
      | start => exact Fixed.in_table P.wheel P.finite t
      | step _ e _ =>
        exact e.elim (fun a => (P.finite.2 _ _ a).2) (fun a => (P.finite.2 _ _ a).1)
    exact (P.before_last_pair Q h close m).mp path.ends
  intro path
  refine Fixed.stay_inside path ?_
  intro a k
  have m : a ∈ l := by
    cases k with
    | start => exact Fixed.in_table P.wheel P.finite t
    | step _ e _ =>
      exact e.elim (fun a => (P.finite.2 _ _ a).2) (fun a => (P.finite.2 _ _ a).1)
  exact (P.before_last_pair Q h close m).mpr k.ends

theorem at_seven {a b : Ink} {p q : Prop} (s : Roles.Step a b p)
    (z : Roles.Step b A q) (off : a ≠ C) : (a = A ↔ q) ∧ (a = B ↔ ¬q) := by
  by_cases u : q
  · have hb := (Roles.touched z u).resolve_right fun h => nomatch h.2
    rw [hb.1] at s
    have ha : a = A := by
      by_cases g : p
      · exact ((Roles.touched s g).resolve_right fun h => nomatch h.2).1
      have m : A = Shadow.rev a := by simpa [Roles.Step,g] using s
      have r := congrArg Shadow.tau m
      rw [Shadow.tau_rev] at r
      exact (off r.symm).elim
    simp [ha,u]
  have e : A = Shadow.rev b := by simpa [Roles.Step,u] using z
  have hb : b = C := by
    have d := congrArg Shadow.tau e
    rw [Shadow.tau_rev] at d
    exact d.symm
  rw [hb] at s
  simp [Roles.before_c s,u]

theorem Panel.read_seven (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : Q.live η) (close : Q.half η = P.start σ) (mem : u ∈ l)
    (outside : ¬ P.rSide u) (color : P.start σ u = f D)
    (off : Q.history η u 2 ≠ C) :
    (Q.history η u 2 = A ↔ Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) u) ∧
    (Q.history η u 2 = B ↔ ¬ Link (cut G v).edge (P.backOne σ) (f D) (f B) (x t) u) := by
  have eq := P.prior_time Q h close mem
  rw [P.back_one_out σ outside,color] at eq
  have e := P.chart.separate eq
  have new : Q.history η u 4 = A := by
    have v := congrArg Shadow.tau e
    rw [Shadow.tau_rev] at v
    exact v.symm
  have z := valid (pin := lanePin x l) Q.proper η
  have ch := Twin.chart_of_same Q.chart z.2.1
  have st (n : Nat) (k : n < 5) := Fixed.role5_step Q.wheel z.1 ch h.1 u n k
  have one : Roles.Step (Q.history η u 2) (Q.history η u 3)
      (Fixed.runHit G v x f (Q.start η) 2 u) := st 2 (by decide)
  have two : Roles.Step (Q.history η u 3) (Q.history η u 4)
      (Fixed.runHit G v x f (Q.start η) 3 u) := st 3 (by decide)
  rw [new] at two
  rw [← P.before_last_hit Q h close]
  exact at_seven one two off

end Xinghan.Joint
