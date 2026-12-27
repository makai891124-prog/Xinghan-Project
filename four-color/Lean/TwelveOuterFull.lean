import TwelveOuterDouble
import TwelveBound

/-! 在两份都同侧的边上，把容量留给内项。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Face Edge)
open Xinghan.ReturnOrder (Frozen)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


noncomputable def Setup.phaseExpense (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (_i : K G v x l c) (p q : Bool) (d b : V) :=
  orient p (6 * P.drift σ d b) + orient q (6 * P.drift τ d b) - unitOf (¬ P.sharedAD σ τ d)

theorem Setup.phaseExpense_edge (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) (p q : Bool) :
    P.phaseExpense σ τ i p q d b + P.jointScale σ τ i p q b y - P.jointScale σ τ i p q d y ≤ 0 ∧
    P.phaseExpense σ τ i p q b d + P.jointScale σ τ i p q d y - P.jointScale σ τ i p q b y ≤ 0 := by
  have on' := P.shared_iff hs ht db
  by_cases on : P.sharedAD σ τ d
  · have after := on'.mp on
    simp [Setup.phaseExpense,Setup.jointScale,Setup.scale1,Setup.firstLevel,Setup.scale2,Setup.drift,
      on,after,on.1,on.2,after.1,after.2,unitOf,orient]
  have h := P.jointExpense_edge hs hs' ht go go' diff db my dy yb d0 t0 p q
  have hd := unit_nonneg (P.dualHit σ i d)
  have hb := unit_nonneg (P.dualHit σ i b)
  unfold Setup.jointExpense Setup.gateLoad at h
  simp only [Setup.phaseExpense,← on',show unitOf (¬ P.sharedAD σ τ d) = 1 from ite_eq_left on]
  omega

theorem Setup.phaseExpense_le (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (diff : σ i ≠ τ i) (p q : Bool) :
    lineSum (P.phaseExpense σ τ i p q) (fs.flatMap (P.collarAt i)) ≤ 0 := by
  let W := P.jointScale σ τ i p q
  let R (u y : V) := (if P.owner y = some i ∧ P.owner u ≠ some i then W u y else 0) -
    (if P.owner u = some i ∧ P.owner y ≠ some i then W y u else 0)
  apply P.charge_le surface i R _
  · intro a b
    unfold R
    omega
  · intro a b na nb
    simp [R,na,nb]
  · intro y a b face ya ab by' my oa ob
    have m := P.link_edge surface face my oa ob
    have e := P.mem_collar surface m
    have t {z} (ad : mask c z ≠ (f B).1) : stamp (P.history σ z) 0 → stamp (P.history τ z) 0 := by
      rw [P.initial_d hs,P.initial_d ht,P.frozen_ad fix fix' ad]
      exact id
    simp only [R,my,oa,ob,ne_eq,not_true_eq_false,not_false_eq_true,and_self,ite_true,ite_false,Int.sub_zero]
    rcases Ten.zero_edge (P.collar_pair hs e) (P.collar_avoid hs e)
        (P.collar_avoid hs (P.collar_symm e)) with a0|b0
    · exact (P.phaseExpense_edge hs hs' ht go go' diff e my ((cut G v).symm ya) ((cut G v).symm by')
        a0 (t e.1 a0) p q).1
    · exact (P.phaseExpense_edge hs hs' ht go go' diff (P.collar_symm e) my by' ya
        b0 (t e.2.1 b0) p q).2
  · intro u y z uy yz zu off my mz
    obtain ⟨e,h⟩ := P.scales_transfer hs ht go off my mz uy ((cut G v).symm zu) ((cut G v).symm yz)
    simp [R,W,Setup.jointScale,off,my,mz,e,h]

theorem Setup.outer_joint_cost (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs ≤
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) (fs.flatMap (P.collarAt i)) := by
  have total (p q : Bool) (L : List (Edge V)) :
      lineSum (P.phaseExpense σ τ i p q) L =
      orient p (6 * lineSum (P.drift σ) L) + orient q (6 * lineSum (P.drift τ) L) -
        lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L := by
    induction L with
    | nil => simp [orient,lineSum]
    | cons e L ih =>
      rw [line_cons,line_cons,line_cons,line_cons,ih]
      unfold Setup.phaseExpense orient
      split <;> split <;> omega
  have bound (p q : Bool) := P.phaseExpense_le hs hs' ht surface go go' fix fix' diff p q
  specialize bound (decide (0 ≤ P.outerSum fs σ i)) (decide (0 ≤ P.outerSum fs τ i))
  rw [total] at bound
  unfold orient Setup.outerSum at *
  simp only [decide_eq_true_eq] at bound
  split at bound <;> split at bound <;> omega

theorem Setup.combined_budget (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    8 * (P.innerSum fs σ i true).natAbs + 6 * (P.outerSum fs σ i).natAbs +
      6 * (P.outerSum fs τ i).natAbs ≤ (fs.flatMap (P.collarAt i)).length := by
  have := P.shared_inside all surface go τ
  have := P.outer_joint_cost (all σ) (all _) (all τ) surface go go' fix fix' diff
  omega

theorem Setup.short_joint (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0)
    (short : (fs.flatMap (P.collarAt i)).length < 14) :
    P.outerSum fs σ i = 0 ∧ P.outerSum fs τ i = 0 ∧
    (P.innerSum fs σ i true).natAbs = 1 ∧ P.net fs σ i = P.net fs τ i := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have := P.combined_budget all surface go go' fix fix' diff
  have := P.inner_rigid (all σ) (all τ) surface go go' fix fix'
  have := P.integer_balance (all σ) surface go true
  have := P.integer_balance (all τ) surface go' true
  by_cases zero : P.innerSum fs σ i true = 0
  · exact (Nat.not_le.mpr short (P.outer_pair_fourteen (all σ) (all _) (all τ)
      surface links go go' fix fix' diff (by omega) (by omega))).elim
  omega

end Xinghan.Joint
