import ThirteenLowerTag

/-! 将外项从 D 端的时刻 0、6 移到低 A 端对面的时刻 4。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Ten (Face)

noncomputable def Setup.turnBit (P : Setup G v x l f c)
    (σ : Bits G v x l c) (a : V) : Int :=
  if stamp (P.history σ a) 0 then unitOf (stamp (P.history σ a) 4)
  else unitOf (stamp (P.history σ a) 3)

theorem Setup.turn_shift (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (a0 : stamp (P.history σ a) 0) (off : ¬ P.alignedAt σ a) :
    P.drift σ a b + P.turnBit σ b - P.turnBit σ a =
      -unitOf (¬ dimAt (stamp (P.history σ b)) ∧ stamp (P.history σ a) 4) := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  simp only [Setup.turnBit,a0,b0,ite_true,ite_false]
  by_cases hi : dimAt (stamp (P.history σ a))
  · obtain ⟨z,e⟩ := P.high_bit hs ab a0 ((P.mid_bit hs ab).mp hi)
    rw [z]
    by_cases top : dimAt (stamp (P.history σ b))
    · rw [e ((P.mid_bit hs (P.collar_symm ab)).mp top)]
      simp [top,unitOf]
    have b3 := (not_or.mp top).1
    simp [top,b3,unitOf]
  have ad := mt (P.mid_bit hs ab).mpr hi
  have pole : P.pole σ a := ⟨a0,fun t => off (iff_of_true a0 t),ad⟩
  rw [(P.low_bit hs go ab pole).2]
  have a4 := (not_or.mp hi).2
  simp [a4,unitOf]
  omega

noncomputable def Setup.turnPot (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (p q : Bool) (u : V) : Int :=
  if P.doubleOff σ τ u then orient p (2 * P.turnBit σ u) + orient q (2 * P.turnBit τ u)
  else 0

theorem Setup.turn_stride (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (ab : P.collar i a b) (a0 : stamp (P.history σ a) 0)
    (t0 : stamp (P.history τ a) 0) (both : P.doubleOff σ τ a)
    (p q : Bool) :
    P.stride σ τ p q a b + P.turnPot σ τ p q b - P.turnPot σ τ p q a =
      orient p (2 * (-unitOf (¬ dimAt (stamp (P.history σ b)) ∧ stamp (P.history σ a) 4))) +
      orient q (2 * (-unitOf (¬ dimAt (stamp (P.history σ b)) ∧ stamp (P.history τ a) 4))) := by
  have k := P.turn_shift hs go ab a0 both.1
  have t := P.turn_shift ht go' ab t0 both.2
  rw [← P.same_dim hs ht (P.finite.2 _ _ ab.2.2.1).2] at t
  simp only [Setup.stride,Setup.turnPot,both,(P.both_off_iff hs ht ab).mp both,ite_true]
  unfold orient
  split <;> split <;> omega

end Xinghan.Joint
