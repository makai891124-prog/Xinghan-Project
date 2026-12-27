import ThirteenLocalSite

/-!
# 内外项共用同一批出现位置

只要一行同侧，就在外项原先扣掉的备用或空闲位置上支付内项。
两行都异侧时不支出内项的这一笔。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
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

noncomputable def Setup.soloPot (P : Setup G v x l f c)
    (σ : Bits G v x l c) (a : V) : Int :=
  if P.alignedAt σ a then
    if stamp (P.history σ a) 0 then 1 - 2 * unitOf (stamp (P.history σ a) 4)
    else 2 * P.syncH σ a
  else 0

theorem Setup.solo_front (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (on' : P.alignedAt σ a) (a0 : stamp (P.history σ a) 0) :
    (3 * P.sameDet σ a b - (P.soloPot σ b - P.soloPot σ a)).natAbs ≤ 1 := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  have onb := (P.align_iff hs ab).mp on'
  have k := unit_bounds (stamp (P.history σ a) 4)
  simp only [P.det_forward hs ab on' a0,Setup.soloPot,b0,on',onb,a0,ite_true,ite_false]
  by_cases h : P.syncH σ b = 1
  · rw [h]
    omega
  have h0 : P.syncH σ b = 0 := by unfold Setup.syncH at *; split <;> grind only
  rw [h0]
  omega


noncomputable def Setup.bothCharge (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a y : V) :=
  P.fanRead σ τ a y - if P.sharedAD σ τ a then P.fanPot σ τ a
    else P.soloPot σ a + P.soloPot τ a

theorem Setup.both_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) (a0 : stamp (P.history σ a) 0) :
    ((3 * (P.sameDet σ a b + P.sameDet τ a b) + P.bothCharge σ τ b y -
      P.bothCharge σ τ a y).natAbs : Int) ≤ 1 - P.room σ τ i a b := by
  have b0 := (P.collar_pair hs ab).1 0 a0
  have t0 : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  have s := P.align_iff hs ab
  have t := P.align_iff ht ab
  have pay (on' : P.alignedAt σ a ∨ P.alignedAt τ a) : P.room σ τ i a b ≤ 0 := by
    have k := on'.imp s.mp t.mp
    have := unit_nonneg (P.reserve σ τ i a)
    have := unit_nonneg (P.idle σ τ i a)
    unfold Setup.room
    by_cases h : P.reserve σ τ i b
    · rw [show unitOf (P.reserve σ τ i b) = 1 from ite_eq_left h]
      have := unit_nonneg (P.idle σ τ i b)
      omega
    have d : P.idle σ τ i b := ⟨b0,h,k⟩
    rw [show unitOf (P.idle σ τ i b) = 1 from ite_eq_left d]
    have := unit_nonneg (P.reserve σ τ i b)
    omega
  by_cases c : P.sharedAD σ τ a
  · have m := P.fan_front hs ht go go' same same' diff ab my ya by' c a0
    have := pay (Or.inl c.1)
    simp only [Setup.bothCharge,c,(P.shared_iff hs ht ab).mp c,ite_true]
    unfold Setup.fanWeight at m
    omega
  have n := mt (P.shared_iff hs ht ab).mpr c
  have q : P.bothCharge σ τ a y = -(P.soloPot σ a + P.soloPot τ a) := by
    simp [Setup.bothCharge,Setup.fanRead,c]
  have r : P.bothCharge σ τ b y = -(P.soloPot σ b + P.soloPot τ b) := by
    simp [Setup.bothCharge,Setup.fanRead,n]
  rw [q,r]
  by_cases u : P.alignedAt σ a
  · have v : ¬ P.alignedAt τ a := fun e => c ⟨u,e⟩
    have := pay (Or.inl u)
    have := P.solo_front hs ab u a0
    rw [show P.sameDet τ a b = 0 from ite_eq_right v,show P.soloPot τ a = 0 from ite_eq_right v,
      show P.soloPot τ b = 0 from ite_eq_right (mt t.mpr v)]
    omega
  by_cases v : P.alignedAt τ a
  · have := pay (Or.inr v)
    have := P.solo_front ht ab v t0
    rw [show P.sameDet σ a b = 0 from ite_eq_right u,show P.soloPot σ a = 0 from ite_eq_right u,
      show P.soloPot σ b = 0 from ite_eq_right (mt s.mpr u)]
    omega
  have := unit_nonneg (P.reserve σ τ i a)
  have := unit_nonneg (P.reserve σ τ i b)
  have := unit_nonneg (P.idle σ τ i a)
  have := unit_nonneg (P.idle σ τ i b)
  simp only [Setup.room,Setup.sameDet,Setup.soloPot,u,v,mt s.mpr u,mt t.mpr v,ite_false]
  omega

theorem Setup.unmarked_cost (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    12 * (P.innerSum fs σ i true).natAbs +
      6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs ≤
      (fs.flatMap (P.collarAt i)).length := by
  let Q (a b : V) := 3 * (P.sameDet σ a b + P.sameDet τ a b)
  let W (a b : V) := 1 - P.room σ τ i a b
  have bound : (lineSum Q (fs.flatMap (P.collarAt i))).natAbs ≤
      lineSum W (fs.flatMap (P.collarAt i)) := by
    apply P.incidence_bound surface i (P.bothCharge σ τ)
    · intro u y z uy yz zu _ my mz
      unfold Setup.bothCharge
      rw [P.fan_stay hs go τ uy yz zu my mz]
    · intro a b y ab my ya by'
      rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
          (P.collar_avoid hs (P.collar_symm ab)) with h|h
      · exact P.both_front hs ht go go' same same' diff ab my ya by' h
      have rev := P.both_front hs ht go go' same same' diff (P.collar_symm ab) my
        ((cut G v).symm by') ((cut G v).symm ya) h
      have skew {ξ} (live : P.live ξ) : P.sameDet ξ a b = -P.sameDet ξ b a := by
        simp only [Setup.sameDet,P.align_iff live ab,Setup.syncDet]
        split <;> omega
      have := skew hs
      have := skew ht
      unfold Q W
      unfold Setup.room at rev ⊢
      omega
  have total (L : List (Edge V)) : lineSum Q L =
      3 * (lineSum (P.sameDet σ) L + lineSum (P.sameDet τ) L) := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih,Q]
      omega
  let C (u : V) := unitOf (P.reserve σ τ i u)
  let D' (u : V) := unitOf (P.idle σ τ i u)
  have count (L : List (Edge V)) : lineSum W L =
      2 * lineSum (fun a _ => C a) L + lineSum (fun a b => C b - C a) L +
      2 * lineSum (fun a _ => D' a) L + lineSum (fun a b => D' b - D' a) L := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih]
      simp only [W,Setup.room,C,D']
      omega
  rw [total,count,P.collar_gradient hs surface i C,P.collar_gradient hs surface i D',
    P.inner_on_collar hs surface go,P.inner_on_collar ht surface go'] at bound
  have h := P.two_account hs ht surface go go' same same' diff
  have := P.inner_rigid hs ht surface go go' same same'
  unfold C D' at bound
  unfold Setup.reserves at h
  omega

theorem Setup.shared_cost (P : Setup G v x l f c)
    (hs : P.live σ) (_hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    12 * (P.innerSum fs σ i true).natAbs +
      6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs ≤
      (fs.flatMap (P.collarAt i)).length :=
  P.unmarked_cost hs ht surface go go' same same' diff

end Xinghan.Joint
