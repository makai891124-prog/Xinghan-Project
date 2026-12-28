import FourteenFieldWidthResult

/-! 两种自由分量的数量分别转换为指数，整组同时负担两笔容量。 -/

namespace Xinghan.Joint.GateRanks

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

open ColorPatch (port pinned anchored rim)

open PulseMass (live count)
open SignedSum (mark acc)
variable {B C : (V → Bool) → (V → Bool) → Prop}

open Xinghan.Shadow (Ink)
open Xinghan.Ten (outer integer_lift)
open Xinghan.Flux (Surface)
open EqualEvents (decode)
open PhaseMass (mass move)
open RimPhase (track)
open SharedTruth (date)
variable {F H : Time → V → Color}

open ReturnGate (atLayer)
open Xinghan.Fixed (cube_nodup)
variable {k : Nat}

open ReturnMass (tally go tone)
open ReturnGate (first second)

open CrossGate (left right star)

open GateExact (detail)
open GateForest (turn)
open LastPort (loose)
variable {D E W : List V} {φ : V → (V → Bool) → (V → Bool) → Prop}

open FreeAxes (independent covers basis flag)
open FieldWidth (left_exact right_exact left_min right_min)
variable {m j₁ k₁ : Nat}

theorem strict (e : (2:Int)^m = 2^k) : m = k := by
  have h (u v : Nat) (a : u < v) : (2:Int)^u < 2^v := Int.pow_lt_pow_of_lt (by decide) a
  by_cases j : m < k
  · have z := h m k j
    omega
  by_cases j : k < m
  · have z := h k m j
    omega
  omega

theorem transmit (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i p q)
    (c : sample (cut G v) l Y Z ρ (atLayer i 1) r t)
    (h : ReturnGate.forward (pair p q) (pair r t))
    (u : basis (cut G v) l (frame Y i) (pair p q) cA cD D)
    (e : basis (cut G v) l (frame Y (atLayer i 1)) (pair r t) cA cC E) :
    D.length = E.length := by
  apply strict
  rw [← right_exact n a b u,← left_exact n a c e,GateTravel.value n w d a ρ i h]

theorem combined (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q)
    (u : independent (cut G v) l (frame Y i) (pair p q) cA cC D)
    (e : independent (cut G v) l (frame Y i) (pair p q) cA cD E) :
    let N := mass (cut G v) l Y Z ρ
    (2:Int)^(D.length+1) + 2^E.length ≤ N + 1 ∧
    (2:Int)^D.length + 2^(E.length+1) ≤ N + 1 := by
  have j := CrossGate.joint n w d a s b
  have z := left_min n a b u
  have y := right_min n a b e
  dsimp only at j ⊢
  rw [Int.pow_succ,Int.pow_succ]
  omega

theorem single (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q)
    (u : independent (cut G v) l (frame Y i) (pair p q) cA cC D ∨
      independent (cut G v) l (frame Y i) (pair p q) cA cD D) :
    (2:Int)^(D.length+1) ≤ mass (cut G v) l Y Z ρ := by
  have j := CrossGate.joint n w d a s b
  dsimp only at j
  rw [Int.pow_succ]
  rcases u with u|u
  · have z := left_min n a b u
    have y := CrossGate.lower (B := right (pair p q)) b (CrossGate.reflR _)
    omega
  have z := right_min n a b u
  have y := CrossGate.lower (B := left (pair p q)) b (CrossGate.reflL _)
  omega

theorem half_power (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (h : 2 * tally G l Y Z ρ i (left (pair p q)) = N ∨
      2 * tally G l Y Z ρ i (right (pair p q)) = N) : ∃ k : Nat, N = 2^(k+1) := by
  obtain ⟨m,k,u,e⟩ := FieldWidth.powers n a b
  rcases h with h|h
  · exact ⟨m,by rw [Int.pow_succ,← u,Int.mul_comm,h]⟩
  exact ⟨k,by rw [Int.pow_succ,← e,Int.mul_comm,h]⟩

end Xinghan.Joint.GateRanks
