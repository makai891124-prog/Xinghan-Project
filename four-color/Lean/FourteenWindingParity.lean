import FourteenWindingInteger

/-! 至少一处为零，任何两个零都不能隔着一个位置。两条限制来自五圈本身。 -/

namespace Xinghan.Joint.Winding

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}

structure five (Q : Seat → Int) : Prop where
  residue : ∀ i, Q i % 3 = Q i
  some_zero : ∃ i, Q i = 0
  gap : ∀ i, Q i = 0 → Q (next (next i)) ≠ 0
  closed : steps Q = 3 * winding Q

theorem run (m : Completion.scene G s v Y fs) (f : balanced Y fs σ) :
    five (rim Y fs σ) := by
  obtain ⟨g,h,r⟩ := to_color m f
  refine ⟨?_,?_,?_,integral m r⟩
  · intro i
    unfold rim charge
    omega
  · obtain ⟨i,t⟩ := Fixed.has_merge m.wheel h
    exact ⟨next i,(zero m h r _).mpr (by rw [back_next]; exact t)⟩
  intro i e u
  have t := (zero m h r _).mp e
  have a := (zero m h r _).mp u
  rw [back_next] at a
  exact h _ _ (m.wheel.edge (next (next (next i)))) (t.trans a).symm

theorem five.off (v : five Q) (i : Seat) (u : Q i ≠ 0) : signed (mid (Q i)) :=
  mid_nonzero _ (by rw [v.residue]; exact u)

theorem five.second (v : five Q) (i : Seat) (e : Q i = 0) :
    Q (next (next (next i))) ≠ 0 := by
  intro p
  have t := v.gap _ p
  rw [Shadow.cycle] at t
  exact t e

theorem five.even (v : five Q) (n : ¬gates Q) : winding Q = 0 := by
  obtain ⟨i,t⟩ := v.some_zero
  have a := v.off _ (show Q (next i) ≠ 0 from fun u => n ⟨i,t,u⟩)
  have b := v.off _ (v.gap i t)
  have c := v.off _ (v.second i t)
  have d := v.off _ (show Q (next (next (next (next i)))) ≠ 0 from
    fun u => n ⟨_,u,by rw [Shadow.cycle]; exact t⟩)
  have e := v.closed
  rw [steps,at_start _ i,t,show mid 0 = 0 from rfl] at e
  unfold signed at a b c d
  omega

theorem five.odd (v : five Q) (z : gates Q) : signed (winding Q) := by
  obtain ⟨i,t,u⟩ := z
  have b := v.off _ (v.gap i t)
  have c := v.off _ (v.second i t)
  have d := v.off _ (v.second _ u)
  have e := v.closed
  rw [steps,at_start _ i,t,u,show mid 0 = 0 from rfl] at e
  unfold signed at *
  omega

end Xinghan.Joint.Winding
