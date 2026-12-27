import TwelveOuterGauge

/-! 一次面邻接最多允许一个方向有单位跳量。 -/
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


theorem Setup.slot_bound (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (db : P.collar i d b) (d0 : stamp (P.history σ d) 0)
    (slot : P.slot σ b y) :
    6 * P.drift σ d b + P.firstGauge σ i b y - P.firstGauge σ i d y = 0 ∧
      P.gateLoad σ i d b = 0 := by
  have bd := P.collar_symm db
  have b0 := (P.collar_pair hs db).1 0 d0
  have b3 : ¬ stamp (P.history σ b) 3 := ((P.collar_clock hs bd).sparse 1 slot.1).2
  have no : ¬ P.moveEvent σ d b := fun h => b3 h.2.2.2
  have rev : ¬ P.moveEvent σ b d := fun h => b0 h.1
  have f0 : P.flow σ d b = 0 := by simp [Setup.flow,unitOf,no,rev]
  have da : ¬ P.dualHit σ i d := fun h => ((P.opening hs db).1.mp h.1).1 d0
  have ba : ¬ P.dualHit σ i b := fun h => ((P.opening hs bd).1.mp h.1).2 slot.1
  have zero : P.gateLoad σ i d b = 0 := by simp [Setup.gateLoad,unitOf,da,ba]
  refine ⟨?_,zero⟩
  by_cases on' : P.alignedAt σ d
  · simp [Setup.drift,Setup.firstGauge,on',(P.align_iff hs db).mp on']
  have off := mt (P.align_iff hs db).mpr on'
  have d7 : ¬ stamp (P.history σ d) 7 := fun e => on' (iff_of_true d0 e)
  have b7 := (Ten.seven_edge (P.collar_pair hs db) (P.collar_avoid hs db)
    (P.collar_avoid hs bd)).resolve_left d7
  have small := P.jumpSix_forward hs hs' go db d0 b7
  have hb : P.heightSix σ i b = 1 := by simp [Setup.heightSix,sixLevel,b0,b3,slot.1,slot.2.1]
  change 6 * P.flow σ d b + P.heightSix σ i b - P.heightSix σ i d +
      P.gateLoad σ i d b ≤ 1 ∧
    -(6 * P.flow σ d b + P.heightSix σ i b - P.heightSix σ i d) +
      P.gateLoad σ i d b ≤ 1 at small
  have hd : P.heightSix σ i d = 0 ∨ P.heightSix σ i d = 2 := by
    have choices : P.heightSix σ i d = 0 ∨ P.heightSix σ i d = 2 ∨ P.heightSix σ i d = 4 := by
      simp only [Setup.heightSix,sixLevel,d0,ite_true]
      grind only
    omega
  have same : P.firstGauge σ i d y = 2 := by
    unfold Setup.firstGauge
    rw [ite_eq_right on']
    rcases hd with h|h
    · exact ite_eq_left (.inr ⟨⟨d0,d7,((P.center_iff hs db).mp h).2⟩,slot.2.2⟩)
    · simp [h]
  rw [same]
  simp [Setup.firstGauge,Setup.drift,on',off,slot,f0]

theorem Setup.first_bound (P : Setup G v x l f c) (hs : P.live σ)
    (hs' : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) :
    let j := 6 * P.drift σ d b + P.firstGauge σ i b y - P.firstGauge σ i d y
    let load := P.gateLoad σ i d b + unitOf (P.slot σ b y)
    j + load ≤ 1 ∧ -j + load ≤ 1 := by
  by_cases slot : P.slot σ b y
  · obtain ⟨k,g⟩ := P.slot_bound hs hs' go db d0 slot
    simp only [k,g,unitOf,slot,ite_true]
    omega
  have bd := P.collar_symm db
  have b0 := (P.collar_pair hs db).1 0 d0
  have da : ¬ P.dualHit σ i d := fun h => ((P.opening hs db).1.mp h.1).1 d0
  by_cases on' : P.alignedAt σ d
  · have h : unitOf (P.dualHit σ i b) ≤ 1 := by unfold unitOf; split <;> decide
    simp only [Setup.drift,Setup.firstGauge,Setup.gateLoad,on',(P.align_iff hs db).mp on',
      ite_true,show unitOf (P.slot σ b y) = 0 from ite_eq_right slot,
      show unitOf (P.dualHit σ i d) = 0 from ite_eq_right da]
    omega
  have off := mt (P.align_iff hs db).mpr on'
  have d7 : ¬ stamp (P.history σ d) 7 := fun e => on' (iff_of_true d0 e)
  have b7 := (Ten.seven_edge (P.collar_pair hs db) (P.collar_avoid hs db)
    (P.collar_avoid hs bd)).resolve_left d7
  have no : ¬ P.slot σ d y := fun h => ((P.collar_clock hs db).sparse 0 d0).1 h.1
  have nb : ¬ P.pole σ b := fun h => b0 h.1
  have nd : ¬ (P.pole σ d ∧ ¬ P.faith σ y) :=
    fun h => slot (P.anti_slot hs db my dy yb d0 h.1.2.2 (P.pole_neighbor hs go db h.1).1 h.2)
  simp only [Setup.drift,Setup.firstGauge,on',off,ite_false,no,nb,slot,false_and,false_or,nd,
    show unitOf False = 0 from ite_eq_right id,Int.add_zero]
  exact P.jumpSix_forward hs hs' go db d0 b7

theorem Setup.second_bound (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live τ) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) :
    let j := 4 * P.drift τ d b + P.secondGauge σ τ b y - P.secondGauge σ τ d y;
    -unitOf (P.slot σ b y) ≤ j ∧ j ≤ unitOf (P.slot σ b y) := by
  have bd := P.collar_symm db
  have sd : ¬ P.slot σ d y := fun h => ((P.collar_clock hs db).sparse 0 d0).1 h.1
  have b0 := (P.collar_pair ht db).1 0 t0
  have nb : ¬ P.pole τ b := fun h => b0 h.1
  have rev : ¬ P.moveEvent τ b d := fun h => b0 h.1
  by_cases on' : P.pole τ d ∧ P.faith τ y
  · have anti := (P.mark_opposite hs ht diff db.1 dy my d0 on'.1).mp on'.2
    obtain ⟨bc,iff'⟩ := P.pole_neighbor ht go' db on'.1
    have ad := on'.1.2.2
    rw [← P.half_mask hs ht] at bc ad
    have slot := P.anti_slot hs db my dy yb d0 ad bc anti
    have off : ¬ P.alignedAt τ d := fun h => on'.1.2.1 (h.mp t0)
    simp only [Setup.secondGauge,Setup.drift,Setup.flow,unitOf,iff',slot,rev,off,sd,on',true_and,ite_true,ite_false]
    split <;> omega
  have no : ¬ P.moveEvent τ d b := by
    intro h
    have ad := ((P.center_iff ht db).mp (P.event_center ht bd h)).2
    exact on' ⟨⟨t0,((P.collar_clock ht db).sparse 6 h.2.1).1,ad⟩,
      (P.event_marks_inside ht bd h my yb dy).trans (P.pole_mark ht db.1 t0 ad dy)⟩
  have zero : P.drift τ d b = 0 := by simp [Setup.drift,Setup.flow,no,rev,unitOf]
  simp only [Setup.secondGauge,zero,sd,nb,false_and,on',ite_false,unitOf]
  split
  · split <;> omega
  · omega

end Xinghan.Joint
