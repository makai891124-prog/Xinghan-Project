import TwelveOuterSum

/-! 同一张表按不同的起点读取。两个符号分别选择，未假设两个环流同向。 -/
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


def orient (p : Bool) (v : Int) := if p then v else -v

noncomputable def Setup.expense (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (p q : Bool) (d b : V) :=
  orient p (6 * P.drift σ d b) + orient q (4 * P.drift τ d b) + P.gateLoad σ i d b - 1

noncomputable def Setup.gauge (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (p q : Bool) (u y : V) :=
  orient p (P.firstGauge σ i u y) + orient q (P.secondGauge σ τ u y)

theorem Setup.drift_swap (P : Setup G v x l f c) (hs : P.live σ)
    (db : P.collar i d b) : P.drift σ b d = -P.drift σ d b := by
  unfold Setup.drift Setup.flow
  rw [P.align_iff hs db]
  split <;> omega

theorem Setup.expense_edge (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) (p q : Bool) :
    P.expense σ τ i p q d b + P.gauge σ τ i p q b y - P.gauge σ τ i p q d y ≤ 0 ∧
    P.expense σ τ i p q b d + P.gauge σ τ i p q d y - P.gauge σ τ i p q b y ≤ 0 := by
  have old := P.first_bound hs hs' go db my dy yb d0
  have fresh := P.second_bound hs ht go' diff db my dy yb d0 t0
  have rev : P.gateLoad σ i b d = P.gateLoad σ i d b := Int.add_comm _ _
  unfold Setup.expense Setup.gauge
  rw [P.drift_swap hs db,P.drift_swap ht db,rev]
  cases p <;> cases q <;> simp only [orient,ite_true,ite_false,Bool.false_eq_true] <;> omega

theorem Setup.expense_le (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (diff : σ i ≠ τ i) (p q : Bool) :
    lineSum (P.expense σ τ i p q) (fs.flatMap (P.collarAt i)) ≤ 0 := by
  let W := P.gauge σ τ i p q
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
    · exact (P.expense_edge hs hs' ht go go' diff e my ((cut G v).symm ya) ((cut G v).symm by')
        a0 (t e.1 a0) p q).1
    · exact (P.expense_edge hs hs' ht go go' diff (P.collar_symm e) my by' ya
        b0 (t e.2.1 b0) p q).2
  · intro u y z uy yz zu off my mz
    obtain ⟨e,h⟩ := P.gauges_transfer hs ht go go' off my mz uy ((cut G v).symm zu) ((cut G v).symm yz)
    simp [R,W,Setup.gauge,off,my,mz,e,h]

theorem Setup.outer_pair_budget (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 4 * (P.outerSum fs τ i).natAbs +
      2 * P.dualCount fs σ i ≤ ((fs.flatMap (P.collarAt i)).length : Int) := by
  have total (p q : Bool) (L : List (Edge V)) :
      lineSum (P.expense σ τ i p q) L =
      orient p (6 * lineSum (P.drift σ) L) + orient q (4 * lineSum (P.drift τ) L) +
        lineSum (P.gateLoad σ i) L - (L.length : Int) := by
    induction L with
    | nil => simp [orient,lineSum]
    | cons e L ih =>
      rw [line_cons,line_cons,line_cons,line_cons,ih,List.length_cons]
      unfold Setup.expense orient
      split <;> split <;> omega
  have bound (p q : Bool) := P.expense_le hs hs' ht surface go go' fix fix' diff p q
  specialize bound (decide (0 ≤ P.outerSum fs σ i)) (decide (0 ≤ P.outerSum fs τ i))
  rw [total,P.gateLoad_total hs surface i] at bound
  unfold orient Setup.outerSum at *
  simp only [decide_eq_true_eq] at bound
  split at bound <;> split at bound <;> omega

theorem Setup.outer_pair_twelve (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (diff : σ i ≠ τ i) (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0) :
    12 ≤ (fs.flatMap (P.collarAt i)).length := by
  obtain ⟨_,_,_,_,_,_,_,gate,_,path,_⟩ := P.outer_bypass hs hs' surface links go nz
  have := (P.dualCount_one hs surface gate (P.prefix_hits path)).1
  have := P.outer_pair_budget hs hs' ht surface go go' fix fix' diff
  omega

end Xinghan.Joint
