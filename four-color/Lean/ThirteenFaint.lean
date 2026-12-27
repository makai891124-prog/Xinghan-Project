import ThirteenBothCost

/-!
# 半程落在 AD 的外端点

只看非共同同侧的面。两端至少一端在半程属于 BC。
D 初色端若半程在 AD，原始合读数的绝对值为 2。
A 初色端若半程在 AD，原始合读数必为零。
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

def Setup.faint (P : Setup G v x l f c) (σ τ : Bits G v x l c) (u : V) :=
  ¬ P.sharedAD σ τ u ∧ ¬ dimAt (stamp (P.history σ u))

def Setup.faintD (P : Setup G v x l f c) (σ τ : Bits G v x l c) (u : V) :=
  P.faint σ τ u ∧ stamp (P.history σ u) 0

def Setup.faintA (P : Setup G v x l f c) (σ τ : Bits G v x l c) (u : V) :=
  P.faint σ τ u ∧ ¬ stamp (P.history σ u) 0

theorem Setup.frozen_zero (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) : stamp (P.history σ a) 0 ↔ stamp (P.history τ a) 0 := by
  rw [P.initial_d hs,P.frozen_ad same same' ab.1,P.initial_d ht]

theorem Setup.faint_near (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) (a0 : stamp (P.history σ a) 0)
    (low : P.faint σ τ a) : dimAt (stamp (P.history σ b)) := by
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have ad := mt (P.mid_bit hs ab).mpr low.2
  apply (P.mid_bit hs (P.collar_symm ab)).mpr
  by_cases h : P.alignedAt σ a
  · have n : ¬ P.alignedAt τ a := fun k => low.1 ⟨h,k⟩
    rw [P.half_mask hs ht] at ad ⊢
    exact (P.pole_neighbor ht go' ab ⟨t0,fun m => n (iff_of_true t0 m),ad⟩).1
  exact (P.pole_neighbor hs go ab ⟨a0,fun m => h (iff_of_true a0 m),ad⟩).1

theorem Setup.faint_single (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) (lb : P.faint σ τ b) : ¬ P.faint σ τ a := by
  intro la
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact lb.2 (P.faint_near hs ht go go' same same' ab a0 la)
  exact la.2 (P.faint_near hs ht go go' same same' (P.collar_symm ab) b0 lb)

theorem Setup.dim_gap (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0)
    (hi : dimAt (stamp (P.history σ a))) (lo : ¬ dimAt (stamp (P.history σ b))) :
    P.oppPass σ a b y = 0 := by
  by_cases h : P.alignedAt σ a
  · exact ite_eq_left h
  have n : ¬ stamp (P.history σ a) 7 := fun e => h (iff_of_true a0 e)
  have b7 := (Ten.seven_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_left n
  have z := (P.mark_profile hs go ab my ya by' a0 b7).2 hi
  rcases P.opp_allow hs go ab my ya by' a0 with zero|k
  · exact zero
  exact (lo (z.mp (k.resolve_right (fun u => u.1 hi)).2.1).1).elim

theorem Setup.faintA_front (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (lb : P.faintA σ τ b) :
    P.slotRead σ τ false y a b = 0 ∧ P.oldSlot σ τ y a b = -1 := by
  have a0 := (Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab))).resolve_right lb.2
  have t0 := (P.frozen_zero hs ht same same' ab).mp a0
  have off := mt (P.shared_iff hs ht ab).mp lb.1.1
  have hi := byContradiction (p := dimAt (stamp (P.history σ a)))
    fun k => P.faint_single hs ht go go' same same' ab lb.1 ⟨off,k⟩
  have h := P.dim_gap hs go ab my ya by' a0 hi lb.1.2
  have g := P.dim_gap ht go' ab my ya by' t0 ((P.same_dim hs ht (P.finite.2 _ _ ya).2).mp hi)
    (mt (P.same_dim hs ht (P.finite.2 _ _ by').1).mpr lb.1.2)
  simp [Setup.slotRead,Setup.oldSlot,h,g,Setup.sharedPot,off,a0,lb.2,hi,unitOf]

end Xinghan.Joint
