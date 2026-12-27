import ThirteenHighRead

/-!
# 一个绝对值四的出现只能进四栏之一

两行分别观察对方的高位份额，再各按本行入口是否命中分栏。
-/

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

def FourPart (p n s k t j : Int) : Prop :=
  (s.natAbs : Int) + k.natAbs + t.natAbs + j.natAbs = 2*(p+n) ∧
  (k ≠ 0 → s = 0 ∧ t = 0 ∧ j = 0 ∧
    ((p = 1 ∧ n = 0 ∧ k = 2) ∨ (p = 0 ∧ n = 1 ∧ k = -2)))

theorem four_partition {p n s t a b c d : Int} (v : s=0 ∨ s=2)
    (w : t=0 ∨ t=2) (h : s+t=2*p) (z : n=0) (k : p ≤ 1)
    (i : (a=t ∧ b=0) ∨ (a=0 ∧ b=t)) (j : (c=s ∧ d=0) ∨ (c=0 ∧ d=s)) :
    FourPart p n a b c d ∧ FourPart n p (-a) (-b) (-c) (-d) := by
  have hp : p ≥ 0 := by omega
  have e : a ≥ 0 ∧ b ≥ 0 ∧ c ≥ 0 ∧ d ≥ 0 ∧ a+b+c+d = 2*p := by omega
  have q : b ≠ 0 → b = 2 := by omega
  unfold FourPart
  omega

theorem Setup.part_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) :
    FourPart (P.rawTick σ τ 4 true y a b) (P.rawTick σ τ 4 false y a b)
      (P.shareAt σ τ true y a b) (P.shareAt σ τ false y a b)
      (P.shareAt τ σ true y a b) (P.shareAt τ σ false y a b) ∧
    FourPart (P.rawTick σ τ 4 false y a b) (P.rawTick σ τ 4 true y a b)
      (-P.shareAt σ τ true y a b) (-P.shareAt σ τ false y a b)
      (-P.shareAt τ σ true y a b) (-P.shareAt τ σ false y a b) := by
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have s := (P.high_front hs go ab my ya by' a0).1
  have t := (P.high_front ht go' ab my ya by' t0).1
  have eq := P.high_sum_forward hs ht go go' same same' diff ab my ya by' a0
  have lim : P.rawTick σ τ 4 true y a b ≤ 1 := (unit_bounds _).2
  have parts (σ τ : Bits G v x l c) :
      (P.shareAt σ τ true y a b = P.highPart τ y a b ∧ P.shareAt σ τ false y a b = 0) ∨
      (P.shareAt σ τ true y a b = 0 ∧ P.shareAt σ τ false y a b = P.highPart τ y a b) := by
    by_cases q : P.port σ a ∨ P.port σ b <;> simp [Setup.shareAt,q]
  exact four_partition s t eq.1 eq.2 lim (parts σ τ) (parts τ σ)

theorem Setup.four_part (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    FourPart (P.rawTick σ τ 4 true y a b) (P.rawTick σ τ 4 false y a b)
      (P.shareAt σ τ true y a b) (P.shareAt σ τ false y a b)
      (P.shareAt τ σ true y a b) (P.shareAt τ σ false y a b) := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with h|h
  · exact (P.part_front hs ht go go' same same' diff ab my ya by' h).1
  have k := (P.part_front hs ht go go' same same' diff (P.collar_symm ab)
    my ((cut G v).symm by') ((cut G v).symm ya) h).2
  simpa only [P.tick_swap hs ht ab,Bool.not_false,Bool.not_true,
    P.share_skew ht ab,P.share_skew hs ab,Int.neg_neg] using k

end Xinghan.Joint
