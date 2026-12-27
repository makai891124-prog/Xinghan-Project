import ThirteenMixedPass

/-!
# 内项只需两行的十六倍下界

三类对边共用同一个顶点函数。混合项先和异侧传递量一起相减，
不再给同一条边的两种用途分配两份容量。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Stamp Edge)
open Xinghan.ReturnOrder (Frozen)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

noncomputable def Setup.junctionPot (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a : V) : Int :=
  if P.alignedAt σ a then
    if P.alignedAt τ a then 4 * P.fanPot σ τ a else 3 * P.crossPot σ τ a
  else if P.alignedAt τ a then 3 * P.crossPot τ σ a else 3 * P.sharedPot σ τ a

noncomputable def Setup.contribution (P : Setup G v x l f c)
    (σ τ : Bits G v x l c) (a b y : V) : Int :=
  12 * (P.sameDet σ a b + P.sameDet τ a b) - (P.junctionPot σ τ b - P.junctionPot σ τ a) +
    4 * P.fanRead σ τ b y - 4 * P.fanRead σ τ a y - 3 * (P.oppPass σ a b y + P.oppPass τ a b y)

theorem Setup.contribution_front (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) : ((P.contribution σ τ a b y).natAbs : Int) ≤
      4 - unitOf (¬ P.sharedAD σ τ a) := by
  have t0 : stamp (P.history τ a) 0 := by
    rw [P.initial_d ht,← P.frozen_ad same same' ab.1,← P.initial_d hs]
    exact a0
  have s := P.align_iff hs ab
  have t := P.align_iff ht ab
  by_cases h : P.sharedAD σ τ a
  · have q := P.fan_front hs ht go go' same same' diff ab my ya by' h a0
    have r := (P.shared_iff hs ht ab).mp h
    simp only [Setup.contribution,Setup.junctionPot,h.1,h.2,r.1,r.2,ite_true]
    have z : P.oppPass σ a b y = 0 := ite_eq_left h.1
    have z' : P.oppPass τ a b y = 0 := ite_eq_left h.2
    rw [z,z',show unitOf (¬ P.sharedAD σ τ a) = 0 by simp [unitOf,h]]
    unfold Setup.fanWeight at q
    omega
  have r := mt (P.shared_iff hs ht ab).mpr h
  have af : P.fanRead σ τ a y = 0 := ite_eq_right (fun u => h u.1)
  have bf : P.fanRead σ τ b y = 0 := ite_eq_right (fun u => r u.1)
  rw [Setup.contribution,af,bf,show unitOf (¬ P.sharedAD σ τ a) = 1 by simp [unitOf,h]]
  by_cases u : P.alignedAt σ a
  · have v : ¬ P.alignedAt τ a := fun e => h ⟨u,e⟩
    have z : P.oppPass σ a b y = 0 := ite_eq_left u
    have k : P.sameDet τ a b = 0 := ite_eq_right v
    simp only [Setup.junctionPot,u,s.mp u,v,mt t.mpr v,ite_true,ite_false,k,z,Int.add_zero,Int.zero_add]
    have := P.single_read hs ht go go' diff ab my ya by' u v a0 t0
    omega
  by_cases v : P.alignedAt τ a
  · have z : P.oppPass τ a b y = 0 := ite_eq_left v
    have k : P.sameDet σ a b = 0 := ite_eq_right u
    simp only [Setup.junctionPot,u,mt s.mpr u,v,t.mp v,ite_true,ite_false,k,z,Int.add_zero,Int.zero_add]
    have := P.single_read ht hs go' go (Ne.symm diff) ab my ya by' v u t0 a0
    omega
  have k : P.sameDet σ a b = 0 := ite_eq_right u
  have l : P.sameDet τ a b = 0 := ite_eq_right v
  have q := P.forward_allow hs ht surface go go' same same' diff nz ab my ya by' a0
  rw [show unitOf (¬P.sharedAD σ τ a) = 1 by simp [unitOf,h]] at q
  simp only [Setup.junctionPot,u,mt s.mpr u,v,mt t.mpr v,ite_false,k,l]
  omega

theorem Setup.contribution_unit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    ((P.contribution σ τ a b y).natAbs : Int) ≤
      4 - unitOf (¬ P.sharedAD σ τ a) := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
      (P.collar_avoid hs (P.collar_symm ab)) with h|h
  · exact P.contribution_front hs ht surface go go' same same' diff nz ab my ya by' h
  have rev := P.contribution_front hs ht surface go go' same same' diff nz
    (P.collar_symm ab) my ((cut G v).symm by') ((cut G v).symm ya) h
  have skew {ξ} (live : P.live ξ) :
      P.sameDet ξ a b = -P.sameDet ξ b a ∧ P.oppPass ξ a b y = -P.oppPass ξ b a y := by
    simp only [Setup.sameDet,P.align_iff live ab,Setup.syncDet,Setup.oppPass]
    split <;> omega
  obtain ⟨a₁,b₁⟩ := skew hs
  obtain ⟨a₂,b₂⟩ := skew ht
  rw [← P.shared_iff hs ht ab] at rev
  unfold Setup.contribution at rev ⊢
  omega

end Xinghan.Joint
