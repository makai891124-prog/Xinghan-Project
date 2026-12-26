import ElevenRoadFan

/-!
# 唯一丢失入口的一整圈内邻点共用一个时间标定

在失去入口 b 之前，借助相邻的事件对边标定一个内点。
之后沿 b 的每一张内侧三角面传播。最后共同门在新起点的时刻 2 必读 D。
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


open Xinghan.Ten (stamp recent)

theorem Setup.adjacent_alternates (P : Setup G v x l f c) (ht : P.live τ)
    (b1 : stamp (P.history τ b) 1) (by' : (cut G v).edge b y)
    (my : P.owner y = some i) :
    P.history τ y 2 = A ↔ ¬ stamp (P.history τ y) 2 := by
  have no : ¬ stamp (P.history τ y) 0 := by
    intro h
    rcases P.start_inside my τ with hc|hc <;>
      exact nomatch P.chart.separate (hc.symm.trans ((P.initial_d ht).mp h))
  have no1 : ¬ stamp (P.history τ y) 1 := fun e => P.hist_ne ht by' 1 (Eq.trans b1 (Eq.symm e))
  have h := open_a (P.open_time ht (P.finite.2 _ _ by').2) 0 (by decide)
  change P.history τ y 2 = A ↔ ¬ (stamp (P.history τ y) 0 ∨ stamp (P.history τ y) 1 ∨ stamp (P.history τ y) 2) at h
  simpa only [no,no1,false_or] using h

theorem Setup.fan_clock (P : Setup G v x l f c) (_hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ob : P.owner b ≠ some i) (test : V → Prop) (yes : test b)
    (count : lineSum (fun a _ => unitOf (test a)) (fs.flatMap (P.collarAt i)) = 1)
    (b1 : stamp (P.history τ b) 1)
    (by' : (cut G v).edge b y) (bz : (cut G v).edge b z)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (initial : P.start σ y = f C ↔ ¬ stamp (P.history τ y) 2) :
    P.start σ z = f C ↔ ¬ stamp (P.history τ z) 2 := by
  apply P.fan_partition surface links ob test yes count
    (fun u => P.start σ u = f C ↔ ¬ stamp (P.history τ u) 2) _ by' bz my mz initial
  intro u w mu mw face
  have edges : (cut G v).edge u b ∧ (cut G v).edge b w ∧ (cut G v).edge w u := by
    rcases face with m|m|m
    · exact surface.1 _ m
    · obtain ⟨e,h,k⟩ := surface.1 _ m
      exact ⟨k,e,h⟩
    · obtain ⟨e,h,k⟩ := surface.1 _ m
      exact ⟨h,k,e⟩
  obtain ⟨ub,bw,wu⟩ := edges
  have cu := P.start_inside mu σ
  have cw := P.start_inside mw σ
  have ne : P.start σ w ≠ P.start σ u := (valid (pin := lanePin x l) P.proper σ).1 _ _ wu
  have au := P.adjacent_alternates ht b1 ((cut G v).symm ub) mu
  have aw := P.adjacent_alternates ht b1 bw mw
  have q := P.hist_ne ht wu 2
  unfold stamp at *
  grind only

theorem Setup.read_fan (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (bd : P.collar i b d) (ev : P.moveEvent σ d b)
    (count : P.oldCount fs σ i - P.dualCount fs σ i = 1)
    (bz : (cut G v).edge b z) (mz : P.owner z = some i) :
    P.start σ z = f C ↔ P.history (toggleAt i σ) z 2 = A := by
  let τ := toggleAt i σ
  obtain ⟨d0,d6,d3,b3⟩ := ev
  have db := P.collar_symm bd
  have ad : mask (P.half σ) d ≠ (f B).1 := mt (P.mid_bit hs db).mpr (not_or.mpr
    ⟨d3,fun h => ((P.collar_clock hs db).sparse 4 h).2 d6⟩)
  have lost := P.lost_opening hs ht bd b3 d6 d0
  have b1 := (P.opening hs bd).2 lost.1
  obtain ⟨b2,hd⟩ := P.opposite_middle hs bd b1 d0 ((P.mid_bit hs bd).mp (.inl b3)) ad
  obtain ⟨y,my,yb,dy⟩ := bd.2.2.2
  have mi := P.bc_iff.mpr ⟨y,my⟩
  have ob : P.owner b ≠ some i := fun m => bd.1 (P.owner_tag m).1
  have od : P.owner d ≠ some i := fun m => db.1 (P.owner_tag m).1
  have b0 : ¬ stamp (P.history τ b) 0 := by
    rw [P.initial_d ht,← P.outer_common_color mi σ ob,← P.initial_d hs]
    exact (P.collar_pair hs db).1 0 d0
  have n1 : stamp (P.history τ b) 1 :=
    byContradiction fun off => lost.2 ((P.opening ht bd).1.mpr ⟨b0,off⟩)
  rw [P.adjacent_alternates ht n1 bz mz]
  apply P.fan_clock hs ht surface links ob (P.lostGate σ i) lost
    ((P.lostGate_count fs σ i).trans count) n1 ((cut G v).symm yb) bz my mz
  rw [← P.third_reads hs my yb dy b1 b2 hd,P.half_mask hs ht,P.fifth_bc ht (P.finite.2 _ _ yb).1]
  have ot := P.open_time ht (P.finite.2 _ _ yb).1
  constructor
  · exact fun h e => (not_or.mpr (ot.gap 2 (by decide) e)) h
  intro off
  have n0 : stamp (P.history τ d) 0 := by
    rw [P.initial_d ht,← P.outer_common_color mi σ od,← P.initial_d hs]
    exact d0
  have nd : ¬ stamp (P.history τ d) 3 :=
    fun k => ad (by rw [P.half_mask hs ht]; exact (P.mid_bit ht db).mp (.inl k))
  have ck := P.collar_clock ht db
  have da : P.history τ d 3 = A := not_not.mp (mt (ck.notA 1).mpr
    (not_or.mpr ⟨(ck.sparse 0 n0).1,not_or.mpr ⟨(ck.sparse 0 n0).2,nd⟩⟩))
  have y1 : ¬ stamp (P.history τ y) 1 := fun h => P.hist_ne ht yb 1 (Eq.trans h (Eq.symm n1))
  left
  exact byContradiction fun y3 => P.hist_ne ht dy 3 (da.trans
    ((open_a ot 1 (by decide)).mpr (not_or.mpr ⟨y1,not_or.mpr ⟨off,y3⟩⟩)).symm)


/-- 共同门时刻 2 在新实现必须为 D，因此在旧实现中时刻 3、4 均不能为 D。 -/
theorem Setup.shared_after_two (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (h : P.Narrow fs σ i b d z w y u) :
    stamp (P.history (toggleAt i σ) z) 2 ∧
      ¬ stamp (P.history σ z) 3 ∧ ¬ stamp (P.history σ z) 4 ∧
      ∀ a, P.collar i z a → stamp (P.history σ a) 3 ∧ stamp (P.history σ a) 6 := by
  have bd := (P.opposed_gate hs surface op h.gate).1
  obtain ⟨two,one,_⟩ := P.oct_pair hs ht surface links op nz small
  have ya := (P.read_fan hs ht surface links bd h.event (by omega)
    ((cut G v).symm h.steps.2.1) h.interior.1).mp h.color.1
  obtain ⟨a,g⟩ := h.other
  obtain ⟨za,off⟩ := P.opposed_gate hs surface op g
  obtain ⟨old,new⟩ := P.prefix_hits h.prefixPath
  obtain ⟨z0,z1⟩ := (P.opening ht za).1.mp new
  have z2 : stamp (P.history (toggleAt i σ) z) 2 := by
    apply byContradiction
    intro no
    have t := P.collar_clock ht za
    have za' : P.history (toggleAt i σ) z 2 = A := not_not.mp
      (mt (t.notA 0).mpr (not_or.mpr ⟨z0,not_or.mpr ⟨z1,no⟩⟩))
    exact P.hist_ne ht h.steps.1 2 (za'.trans ya.symm)
  have mid := mt (P.mid_bit ht za).mpr (not_or.mpr ((P.collar_clock ht za).sparse 2 z2))
  rw [← P.half_mask hs ht] at mid
  obtain ⟨z3,z4⟩ := not_or.mp (mt (P.mid_bit hs za).mp mid)
  have z7 : stamp (P.history σ z) 7 := byContradiction fun k => off
    (iff_of_false ((P.opening hs za).1.mp old).1 k)
  refine ⟨z2,z3,z4,fun r e => ?_⟩
  have rule := P.prefix_rule hs ht (fun stay => nz (P.net_zero fs stay)) h.prefixPath e z7
  exact ⟨rule.2.2.2.2.2.1 z3,rule.2.2.2.2.2.2 z3 z4⟩

end Xinghan.Joint
