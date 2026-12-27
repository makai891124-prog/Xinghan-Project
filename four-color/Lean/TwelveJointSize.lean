import TwelveSize
import TwelveFlat
import TwelveBridge

/-! 两种方向共用的异侧容量。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

theorem pair_allow {r t y z : Time → Ink} {d e : Int}
    (dc : allowedPass (stamp r) (stamp y) d)
    (ec : allowedPass (stamp t) (stamp z) e)
    (same : dimAt (stamp r) ↔ dimAt (stamp t))
    (sy : dimAt (stamp y) ↔ dimAt (stamp z))
    (fy : y 0 = B ↔ stamp y 8) (fz : z 0 = B ↔ stamp z 8)
    (diff : y 0 = B ↔ z 0 ≠ B) (no : ¬ flatTimes y z) :
    (d + e - unitOf (dimAt (stamp r))).natAbs ≤ 1 := by
  have anti : ¬ (peakAt (stamp y) ∧ peakAt (stamp z)) := by
    unfold peakAt
    unfold flatTimes at no
    grind only
  unfold allowedPass at dc ec
  unfold unitOf
  split <;> grind only

theorem Setup.opp_allow (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (my : P.owner y = some i) (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) :
    allowedPass (stamp (P.history σ a)) (stamp (P.history σ y)) (P.oppPass σ a b y) := by
  unfold Setup.oppPass
  split
  · exact .inl rfl
  next off =>
    have ba := P.collar_symm ab
    have p := P.collar_pair hs ab
    have j := (Ten.seven_edge p (P.collar_avoid hs ab) (P.collar_avoid hs ba)).resolve_left
      (fun t => off (iff_of_true a0 t))
    have m := (P.finite.2 _ _ ya).1
    exact pass_allow (P.collar_clock hs ab) (P.collar_clock hs ba) (P.collar_avoid hs ab)
      (P.open_time hs m) (P.time_ne hs ab.2.2.1) (P.time_ne hs ((cut G v).symm ya))
      (P.time_ne hs by') (P.seam_ends hs my go m) a0 j

def Setup.sharedAD (P : Setup G v x l f c) (σ τ : Bits G v x l c) (a : V) :=
  P.alignedAt σ a ∧ P.alignedAt τ a

noncomputable def Setup.sharedPot (P : Setup G v x l f c) (σ τ : Bits G v x l c) (a : V) :=
  if P.sharedAD σ τ a ∨ ¬ stamp (P.history σ a) 0 then (0 : Int)
  else unitOf (dimAt (stamp (P.history σ a)))

theorem Setup.shared_iff (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) : P.sharedAD σ τ a ↔ P.sharedAD σ τ b :=
  and_congr (P.align_iff hs ab) (P.align_iff ht ab)

theorem Setup.forward_allow (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) (a0 : stamp (P.history σ a) 0) :
    (P.oppPass σ a b y + P.oppPass τ a b y -
      (P.sharedPot σ τ a - P.sharedPot σ τ b)).natAbs ≤ unitOf (¬ P.sharedAD σ τ a) := by
  have on := P.shared_iff hs ht ab
  by_cases shared : P.sharedAD σ τ a
  · simp [Setup.oppPass,Setup.sharedPot,shared,on.mp shared,shared.1,shared.2,unitOf]
  have off := mt on.mpr shared
  have b0 := (P.collar_pair hs ab).1 0 a0
  have a0' : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad fix fix' ab.1,← P.initial_d hs]
    exact a0
  have neq : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have ne : P.history σ y 0 ≠ P.history τ y 0 := by
    intro h
    exact neq ((P.history_ink hs 0 (by decide) y).symm.trans
      ((congrArg f h).trans (P.history_ink ht 0 (by decide) y)))
  obtain ⟨ym,am⟩ := P.finite.2 _ _ ya
  have f₁ := P.seam_ends hs my go ym
  have f₂ := P.seam_ends ht my go' ym
  have flip : P.history σ y 0 = B ↔ P.history τ y 0 ≠ B := by grind only
  have bound := pair_allow (P.opp_allow hs go ab my ya by' a0)
    (P.opp_allow ht go' ab my ya by' a0') (P.same_dim hs ht am) (P.same_dim hs ht ym)
    (seam_bit (P.open_time hs ym) f₁) (seam_bit (P.open_time ht ym) f₂) flip
    (P.pair_not_flat hs ht surface go go' diff nz my)
  simp only [Setup.sharedPot,shared,off,a0,b0,not_true_eq_false,not_false_eq_true,
    or_self,or_true,ite_true,ite_false,Int.sub_zero]
  rw [show unitOf True = 1 by simp [unitOf]]
  omega

theorem Setup.combined_cost (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    4 * (P.innerSum fs σ i true).natAbs ≤
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) (fs.flatMap (P.collarAt i)) := by
  have eq := P.inner_rigid hs ht surface go go' fix fix'
  suffices h : 2 * (P.innerSum fs σ i true + P.innerSum fs τ i true).natAbs ≤
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) (fs.flatMap (P.collarAt i)) by omega
  apply P.pair_bound hs ht surface go go' _ (P.sharedPot σ τ) (fun _ => unit_nonneg _)
  intro a b y ab my ya by'
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab)) with a0|b0
  · exact P.forward_allow hs ht surface go go' fix fix' diff nz ab my ya by' a0
  have rev := P.forward_allow hs ht surface go go' fix fix' diff nz (P.collar_symm ab)
    my ((cut G v).symm by') ((cut G v).symm ya) b0
  rw [P.shared_iff hs ht ab]
  unfold Setup.oppPass at rev ⊢
  rw [P.align_iff hs ab,P.align_iff ht ab]
  by_cases h : P.alignedAt σ b <;> by_cases k : P.alignedAt τ b <;>
    simp only [h,k,ite_true,ite_false] at rev ⊢ <;> omega

end Xinghan.Joint
