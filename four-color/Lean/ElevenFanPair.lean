import ElevenRoadLate

/-!
# 一个只出现一次的 D 门不能在单翻前后都作为有向事件的中心

在中心 d 的内侧三角面上，两个内点的第五时刻分组必不同。
若都属 AD，则时刻 2 均取 D。若都属 BC，则时刻 7 均取 A。
因此整圈内邻点上的第五时刻分组和初始颜色保持同一对应关系。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u y z w : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


open Xinghan.Ten (stamp)

theorem Setup.center_two (P : Setup G v x l f c) (hs : P.live σ)
    (bd : P.collar i b d) (ev : P.moveEvent σ d b)
    (dy : (cut G v).edge d y) (ad : mask (P.half σ) y ≠ (f B).1) :
    stamp (P.history σ y) 2 := by
  have m := (P.finite.2 _ _ dy).2
  have dc := P.collar_clock hs (P.collar_symm bd)
  have da : P.history σ d 4 = A := not_not.mp (mt (dc.notA 2).mpr (not_or.mpr
    ⟨(dc.sparse 0 ev.1).2,not_or.mpr ⟨ev.2.2.1,fun k => (dc.sparse 4 k).2 ev.2.1⟩⟩))
  obtain ⟨off3,off4⟩ := not_or.mp (mt (P.fifth_bc hs m).mpr ad)
  apply byContradiction
  intro off2
  have ya := (open_a (P.open_time hs m) 2 (by decide)).mpr
    (not_or.mpr ⟨off2,not_or.mpr ⟨off3,off4⟩⟩)
  exact P.hist_ne hs dy 4 (da.trans ya.symm)

theorem Setup.center_seven (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ev : P.moveEvent σ d b)
    (my : P.owner y = some i) (dy : (cut G v).edge d y)
    (bc : mask (P.half σ) y = (f B).1) : P.history σ y 7 = A := by
  have m := (P.finite.2 _ _ dy).2
  have oy := P.open_time hs m
  have off5 : ¬ stamp (P.history σ y) 5 := by
    rcases (P.fifth_bc hs m).mp bc with k|k
    · exact (oy.gap 3 (by decide) k).2
    · exact (oy.gap 4 (by decide) k).1
  have off6 : ¬ stamp (P.history σ y) 6 :=
    fun k => P.hist_ne hs dy 6 (Eq.trans ev.2.1 (Eq.symm k))
  have off7 : ¬ stamp (P.history σ y) 7 := by
    intro k
    rcases P.seam_ends hs my go m with ⟨_,e⟩|⟨_,e⟩
    · exact (oy.gap 7 (by decide) k).1 e
    · exact (oy.gap 7 (by decide) k).2 e
  exact (open_a oy 5 (by decide)).mpr (not_or.mpr ⟨off5,not_or.mpr ⟨off6,off7⟩⟩)

theorem Setup.center_alternates (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (bd : P.collar i b d) (ev : P.moveEvent σ d b)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (dy : (cut G v).edge d y) (dz : (cut G v).edge d z) (zy : (cut G v).edge z y) :
    (P.start σ y = f C ↔ mask (P.half σ) y = (f B).1) ↔
    (P.start σ z = f C ↔ mask (P.half σ) z = (f B).1) := by
  have diff : P.start σ z ≠ P.start σ y :=
    (valid (pin := lanePin x l) P.proper σ).1 _ _ zy
  have cy := P.start_inside my σ
  have cz := P.start_inside mz σ
  have noBC (a : mask (P.half σ) y = (f B).1) (r : mask (P.half σ) z = (f B).1) :
      False := P.hist_ne hs zy 7 ((P.center_seven hs go ev mz dz r).trans
        (P.center_seven hs go ev my dy a).symm)
  have noAD (a : mask (P.half σ) y ≠ (f B).1) (r : mask (P.half σ) z ≠ (f B).1) :
      False := P.hist_ne hs zy 2 (Eq.trans (P.center_two hs bd ev dz r)
        (Eq.symm (P.center_two hs bd ev dy a)))
  grind only

theorem Setup.event_marks_inside (P : Setup G v x l f c) (hs : P.live σ)
    (bd : P.collar i b d) (ev : P.moveEvent σ d b) (my : P.owner y = some i)
    (yb : (cut G v).edge y b) (dy : (cut G v).edge d y) :
    P.start σ y = f C ↔ mask (P.half σ) y = (f B).1 := by
  obtain ⟨d0,d6,d3,b3⟩ := ev
  have db := P.collar_symm bd
  have ad : mask (P.half σ) d ≠ (f B).1 := mt (P.mid_bit hs db).mpr (not_or.mpr
    ⟨d3,fun h => ((P.collar_clock hs db).sparse 4 h).2 d6⟩)
  have off1 : ¬ stamp (P.history σ b) 1 := fun k => ((P.collar_clock hs bd).sparse 1 k).2 b3
  have hit := (P.opening hs bd).1.mpr ⟨(P.collar_pair hs db).1 0 d0,off1⟩
  have b1 := (P.opening hs bd).2 hit
  obtain ⟨b2,hd⟩ := P.opposite_middle hs bd b1 d0 ((P.mid_bit hs bd).mp (.inl b3)) ad
  exact (P.third_reads hs my yb dy b1 b2 hd).symm

theorem Setup.center_agreement (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (bd : P.collar i b d) (ed : P.collar i e d)
    (ev : P.moveEvent σ d b) (ev' : P.moveEvent τ d e)
    (test : V → Prop) (yes : test d)
    (count : lineSum (fun a _ => unitOf (test a)) (fs.flatMap (P.collarAt i)) = 1) : σ i = τ i := by
  apply byContradiction
  intro diff
  obtain ⟨y,my,yb,dy⟩ := bd.2.2.2
  obtain ⟨z,mz,ze,dz⟩ := ed.2.2.2
  have old := P.event_marks_inside hs bd ev my yb dy
  have new := P.event_marks_inside ht ed ev' mz ze dz
  let S := fun a => P.start σ a = f C ↔ mask (P.half σ) a = (f B).1
  have same : ∀ u w, P.owner u = some i → P.owner w = some i →
      CyclicFace fs u d w → (S u ↔ S w) := by
    intro u w mu mw face
    have edges : (cut G v).edge u d ∧ (cut G v).edge d w ∧ (cut G v).edge w u := by
      rcases face with m|m|m
      · exact surface.1 _ m
      · obtain ⟨p,r,s'⟩ := surface.1 _ m; exact ⟨s',p,r⟩
      · obtain ⟨p,r,s'⟩ := surface.1 _ m; exact ⟨r,s',p⟩
    exact P.center_alternates hs go bd ev mu mw ((cut G v).symm edges.1) edges.2.1 edges.2.2
  have dest := P.fan_partition surface links (fun m => bd.2.1 (P.owner_tag m).1) test yes count S
    same dy dz my mz old
  unfold S at dest
  rw [P.half_mask hs ht,← new] at dest
  have ne : P.start σ z ≠ P.start τ z := mt (P.bit_eq (P.owner_tag mz).2).mp diff
  have a := P.start_inside mz σ
  have k := P.start_inside mz τ
  grind only

theorem Setup.same_center_impossible (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (bd : P.collar i b d) (ed : P.collar i e d)
    (ev : P.moveEvent σ d b) (ev' : P.moveEvent (toggleAt i σ) d e)
    (test : V → Prop) (yes : test d)
    (count : lineSum (fun a _ => unitOf (test a)) (fs.flatMap (P.collarAt i)) = 1) : False := by
  have eq := P.center_agreement hs ht surface links go bd ed ev ev' test yes count
  simp [toggleAt, ReturnOrder.set_at] at eq

end Xinghan.Joint
