import ThirteenOldCount

/-!
# 两行入口的并集

在两个入口重叠时优先读第一行。谁提供标记只取决于外端点。
因此同一扇区沿内边传播不变，所有标记在整张面表上的和为零。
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


def Setup.eitherPort (P : Setup G v x l f c) (σ τ : Bits G v x l c) (a : V) :=
  P.port σ a ∨ P.port τ a

noncomputable def Setup.eitherMark (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a y : V) : Int :=
  if P.port σ a then P.mark σ τ a y else P.mark τ σ a y

theorem Setup.old_comm (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) (y : V) :
    P.oldSlot τ σ y a b = P.oldSlot σ τ y a b := by
  have samePot {a b} (e : P.collar i a b) : P.sharedPot τ σ a = P.sharedPot σ τ a := by
    have m := (P.finite.2 _ _ e.2.2.1).1
    have s : P.sharedAD τ σ a ↔ P.sharedAD σ τ a := and_comm
    simp only [Setup.sharedPot,s,P.initial_d ht,P.initial_d hs,← P.frozen_ad same same' e.1,
      P.same_dim hs ht m]
  rw [Setup.oldSlot,Setup.oldSlot,samePot ab,samePot (P.collar_symm ab),Int.add_comm]

theorem Setup.either_stay (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (uy : (cut G v).edge u y) (yz : (cut G v).edge y z) (zu : (cut G v).edge z u)
    (off : P.owner u ≠ some i) (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.eitherMark σ τ u y = P.eitherMark σ τ u z := by
  simp only [Setup.eitherMark,P.mark_stay hs go τ uy yz zu off my mz,
    P.mark_stay ht go' σ uy yz zu off my mz]

theorem Setup.either_end (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.eitherMark σ τ b y = if P.eitherPort σ τ b then P.oldSlot σ τ y a b else 0 := by
  by_cases s : P.port σ b
  · rw [Setup.eitherMark,ite_eq_left s,ite_eq_left (show P.eitherPort σ τ b from .inl s)]
    exact P.mark_of_port hs ht go go' same same' diff ab my ya by' s
  by_cases t : P.port τ b
  · rw [Setup.eitherMark,ite_eq_right s,ite_eq_left (show P.eitherPort σ τ b from .inr t),
      P.mark_of_port ht hs go' go same' same (Ne.symm diff) ab my ya by' t,
      P.old_comm hs ht same same' ab]
  simp [Setup.eitherMark,Setup.eitherPort,Setup.mark,s,t]

theorem Setup.either_off (P : Setup G v x l f c)
    (s : P.eitherPort σ τ a) : ¬ P.sharedAD σ τ a := by
  intro k
  rcases s with p|p
  · exact p.1 (k.1.mpr p.2.2)
  exact p.1 (k.2.mpr p.2.2)

theorem Setup.either_unique (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) :
    P.eitherPort σ τ a → ¬ P.eitherPort σ τ b := by
  have d {a b} (e : P.collar i a b) (port : P.eitherPort σ τ a) :
      ¬ stamp (P.history σ a) 0 := by
    rcases port with s|t
    · exact s.1
    rw [P.initial_d hs,P.frozen_ad same same' e.1,← P.initial_d ht]
    exact t.1
  exact fun x y => d (P.collar_symm ab) y
    ((Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab))).resolve_left (d ab x))

noncomputable def Setup.cleared (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (y a b : V) : Int :=
  P.oldSlot σ τ y a b - (P.eitherMark σ τ b y - P.eitherMark σ τ a y)

theorem Setup.clear_local (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.cleared σ τ y a b =
      if P.eitherPort σ τ a ∨ P.eitherPort σ τ b then 0 else P.oldSlot σ τ y a b := by
  rw [Setup.cleared,P.either_end hs ht go go' same same' diff ab my ya by',
    P.either_end hs ht go go' same same' diff (P.collar_symm ab) my ((cut G v).symm by')
      ((cut G v).symm ya),P.old_swap hs ht ab]
  have := P.either_unique hs ht same same' ab
  split <;> split <;> split <;> grind only

end Xinghan.Joint
