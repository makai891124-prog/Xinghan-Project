import TwelveStable
import TwelveTwo

/-!
同一条 BD 边若保持半程颜色，且两个端点均属初始翻动分量，
则第三点通向哪一个 AC 根可由共同的第七时刻记录恢复。
这一步不要求原边在新轨迹中仍属交界圈。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

theorem Setup.common_pair (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (last : Frozen P.bc (P.out σ) (P.out τ)) (e : P.innerStep fs σ i z w)
    (key : selected (P.coilLevel σ z) (P.coilLevel σ w) ∨
      selected (P.coilLevel σ w) (P.coilLevel σ z))
    (zb : P.half σ z = f B) (wd : P.half σ w = f D)
    (tb : P.half τ z = f B) (td : P.half τ w = f D) :
    P.halfCut τ z ∧ P.halfCut τ w := by
  obtain ⟨a,b,sa,sb,az,wa,bz,wb,_,_,_⟩ := P.reset_coil hs surface e
  obtain ⟨_,_,_,_,zw,_⟩ := P.inner_triangle surface e
  obtain ⟨mz,mw⟩ := P.finite.2 _ _ zw
  have b5 : P.history τ z 5 = B := P.chart.separate ((P.five_color_at ht mz).trans tb)
  have d5 : P.history τ w 5 = D := P.chart.separate ((P.five_color_at ht mw).trans td)
  have read {ξ : Bits G v x l c} (live : P.live ξ) (move : P.out ξ i ≠ ξ i)
      (bz : P.half ξ z = f B) (dw : P.half ξ w = f D)
      {u : V} (uz : (cut G v).edge u z) (wu : (cut G v).edge w u) :
      runHit G v x f (P.half ξ) 0 u ↔
        (dimAt (stamp (P.history ξ u)) ↔ ¬ stamp (P.history ξ u) 7) := by
    have b : P.history ξ z 5 = B := P.chart.separate ((P.five_color_at live mz).trans bz)
    have d : P.history ξ w 5 = D := P.chart.separate ((P.five_color_at live mw).trans dw)
    exact P.root_trace live uz wu (((P.open_time live mz).marks 3 (by decide)).2.mp b)
      ((P.seam_ends live e.1 move mz).imp And.right And.right) d
  have test {u : V} (uz : (cut G v).edge u z) (wu : (cut G v).edge w u) :
      runHit G v x f (P.half τ) 0 u ↔ ¬ P.alignedAt σ u := by
    have ad : mask c u ≠ (f B).1 := fun h => P.not_three_owners uz zw wu
      (P.owners_along e.1 ((cut G v).symm uz) h) e.1 e.2.1
    have m := (P.finite.2 _ _ uz).1
    have old : runHit G v x f (P.half σ) 0 u ↔ ¬ P.alignedAt σ u := by
      have b := P.chart.separate ((P.five_color_at hs mz).trans zb)
      have d := P.chart.separate ((P.five_color_at hs mw).trans wd)
      rcases key with k|k
      · exact (P.record_key hs surface go e k uz wu).2 (.inr ⟨b,d⟩)
      · exact (P.record_key hs surface go (P.step_back e) k
          ((cut G v).symm wu) ((cut G v).symm uz)).2 (.inl ⟨d,b⟩)
    rw [read hs go zb wd uz wu,P.same_dim hs ht m,P.trace_preserved hs ht same same' last ad m,
      ← read ht go' tb td uz wu] at old
    exact old
  have ma := (P.finite.2 _ _ az).1
  have ac : Two (P.half τ) (f A) (f C) a := by
    rw [Two,← P.five_color_at ht ma]
    cases k : P.history τ a 5 with
    | A => exact .inl rfl
    | C => exact .inr rfl
    | B => exact (P.hist_ne ht az 5 (k.trans b5.symm)).elim
    | D => exact (P.hist_ne ht wa 5 (d5.trans k.symm)).elim
  have right := P.middle_other ht ma ac (mt (test az wa).mp (not_not.mpr sa))
  have left := (test bz wb).mpr sb
  exact ⟨P.middle_pinch left right bz ((cut G v).symm az),
    P.middle_pinch left right ((cut G v).symm wb) wa⟩

theorem Setup.common_789 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (last : Frozen P.bc (P.out σ) (P.out τ))
    (zy : P.innerStep fs σ i z y) (zw : P.innerStep fs σ i z w)
    (hy : P.coilLevel σ y = 7) (hz : P.coilLevel σ z = 8) (hw : P.coilLevel σ w = 9)
    (stable : P.half σ y = P.half τ y) :
    P.halfCut τ y ∧ P.halfCut τ z ∧ P.halfCut τ w := by
  obtain ⟨yd,zb,wd,_,_,_,_,lock⟩ := P.split_seven_nine hs surface go zy zw hy hz hw
  have eq := (P.stable_78 hs ht surface go go' same same' diff (P.step_back zy) hy hz).mp stable
  have tb := eq.symm.trans zb
  have left := P.common_pair hs ht surface go go' same same' last zy
    (.inl (.inr ⟨hz,.inl hy⟩)) zb yd tb (stable.symm.trans yd)
  have right := P.common_pair hs ht surface go go' same same' last zw
    (.inl (.inr ⟨hz,.inr hw⟩)) zb wd tb (lock τ ht)
  exact ⟨left.2,left.1,right.2⟩

theorem Setup.common_23 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (last : Frozen P.bc (P.out σ) (P.out τ))
    (e : P.innerStep fs σ i y z) (hy : P.coilLevel σ y = 2) (hz : P.coilLevel σ z = 3)
    (stable : P.half σ y = P.half τ y) :
    P.halfCut τ y ∧ P.halfCut τ z := by
  obtain ⟨yd,zb,_⟩ := P.read_23 hs ht surface go go' diff e hy hz
  have eq := (P.stable_23_or_output hs ht surface go go' same same' diff e hy hz stable).resolve_right
    (fun ⟨k,h,ne⟩ => ne (last k h).symm)
  exact (P.common_pair hs ht surface go go' same same' last (P.step_back e)
    (.inr (.inl ⟨hy,hz⟩)) zb yd (eq.symm.trans zb) (stable.symm.trans yd)).symm

end Xinghan.Joint
