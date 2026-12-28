import FourteenPhaseStepsGraph

/-! 从空间邻接推出时间冻结，再从时间冻结推出空间连通。第五位若与另外一个指定第三点相邻，必已沿中间报告的同号路连接到外圈。 -/

namespace Xinghan.Joint.PhaseSteps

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

open RimPhase (state fringe phase roll tick track rooted)
open IndependentFields (shift translate member)
open SignedSum (acc mark)
variable {k₀ : Nat} {P : V → Prop} {X : Type}

theorem synchronized (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (b : state (cut G v) Y p q) (c : state (cut G v) (roll Y) q r)
    (e : (cut G v).edge (Z .t) (Z i₁)) :
    phase (roll Z) q r = tick (phase Z p q) := by
  obtain ⟨u,f,g⟩ := RimPhase.actual w d b a
  let i := atSeat (Xinghan.Shadow.back .r) i₁
  have m : roll Z i = Z i₁ := congrArg Z (Xinghan.Shadow.redo _ _)
  have t : (cut G v).edge (roll Z .r) (roll Z i) := by rw [m]; exact e
  have n : i ≠ .r := fun h => LongChain.read b.ok _ _ t (congrArg (fun j => (p (roll Z j),q (roll Z j))) h.symm)
  have h : feasible (cut G v) (roll Y) (roll Z) (phase (roll Z) q r) := ⟨q,r,c,rfl⟩
  have k : feasible (cut G v) (roll Y) (roll Z) (tick (phase Z p q)) := ⟨q,u,f,g⟩
  funext j
  by_cases x : j = .r
  · subst j
    exact (phase_again (wheel w) d (RimPhase.fringe_roll a) h k t).mpr
      (RimPhase.four a b r i n)
  exact RimPhase.four a b r j x

theorem touches (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (b : state (cut G v) Y p q) (e : (cut G v).edge (Z .t) (Z i₁)) :
    rooted (cut G v) Y q (Z .t) :=
  (RimPhase.iff_rooted w d b a).mpr (fun _ c => synchronized w d a b c e)

end Xinghan.Joint.PhaseSteps
