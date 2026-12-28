import FourteenRimPhaseAdvance

/-! 第五位能否偏离规定的反向由一条精确的空间判据给出。该点所处的中间报告同号分量必须与外圈断开。 -/

namespace Xinghan.Joint.RimPhase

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

open Relative (one)
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
variable {Z U : Seat → V} {ρ τ : Seat → Bool} {i₁ i₂ : Seat}

theorem constant (b : state G Y p q) (d : state G (roll Y) q r)
    (h : patch G q true x y) : (r x = (!p x)) ↔ r y = (!p y) := by
  induction h with
  | start => rfl
  | @step y z t e a ih =>
    have k : G.edge y z := e.elim id (fun h => G.symm h)
    have u : q y = q z := (CrossBalance.apart t).trans (Eq.symm a)
    have m := SquareTurn.off ((b.ok _ _ k).resolve_right (not_not.mpr u))
    have n := SquareTurn.off ((d.ok _ _ k).resolve_left (not_not.mpr u))
    rw [ih,m,n]
    simp

def rooted (G : Graph V) (Y : Seat → V) (q : V → Bool) (x : V) :=
  ∃ i, patch G q true x (Y i)

theorem bound (b : state G Y p q) (d : state G (roll Y) q r) (a : rooted G Y q x) :
    r x = (!p x) := by
  obtain ⟨i,m⟩ := a
  apply (constant b d m).mpr
  have h : beyond .r i = true := (congrFun b.right i).symm.trans (show q (Y i) = true from CrossBalance.apart m)
  rw [show p (Y i) = _ from congrFun b.left i,show r (Y i) = _ from congrFun (next_trace d) i]
  cases i <;> simp_all [TwinNumbers.beyond,atSeat,next,SingleSeat.atOne]

theorem free (b : state G Y p q) (d : state G (roll Y) q r) (k : q x = true)
    (a : ¬rooted G Y q x) :
    ∃ t, state G (roll Y) q t ∧ t x = (!r x) := by
  let L := patch G q true x
  refine ⟨_,make b ?_ (LongChain.change d.ok x true),?_⟩
  · have h (i : Seat) : ¬ L (Y i) := fun g => a ⟨i,g⟩
    have g : trace Y (AgreeSwitch.flipAt L r) = trace Y r := by
      funext i
      simp [trace,AgreeSwitch.flipAt,h]
    exact g.trans (next_trace d)
  have e : L x := .start k
  change AgreeSwitch.flipAt L r x = _
  simp [AgreeSwitch.flipAt,e]

theorem iff_rooted (w : Wheel G v Y) (d : ¬DoubleUse G v) (b : state (cut G v) Y p q)
    (a : fringe (cut G v) Y Z) :
    rooted (cut G v) Y q (Z .t) ↔
    ∀ r, state (cut G v) (roll Y) q r → phase (roll Z) q r = tick (phase Z p q) := by
  refine ⟨fun h _ m => (precise a b).mpr (bound b m h),fun h => ?_⟩
  refine Classical.byContradiction fun e => ?_
  obtain ⟨r,k,_⟩ := can w d b
  obtain ⟨t,n,f⟩ := free b k (boundary a b).2.2.2.2 e
  have u := (precise a b).mp (h t n)
  have i := (precise a b).mp (h r k)
  rw [u,i] at f
  simp at f

end Xinghan.Joint.RimPhase
