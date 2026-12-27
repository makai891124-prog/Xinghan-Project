import TwelveRegionSplit

/-!
# 7 与 8 的半程变化必须同时发生

两份记录都在本位翻向且初始方向相反。第 9 层变为第 4 层，
原第 7、8 层要么同时保持半程颜色并变为 2、3，
要么同时改变半程颜色并变为 6、5。无须预设其它位的取值。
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

theorem Setup.quiet_swap (P : Setup G v x l f c) (ht : P.live τ)
    (yz : (cut G v).edge y z)
    (y0 : P.history τ y 0 = B) (y8 : stamp (P.history τ y) 8)
    (z0 : P.history τ z 0 = C) (z9 : stamp (P.history τ z) 9)
    (ad : mask (P.half τ) y ≠ (f B).1) (bc : mask (P.half τ) z = (f B).1)
    (miss : ¬ runHit G v x f (P.start τ) 4 y) :
    (P.half τ y = f D ∧ P.half τ z = f B ∧ P.coilLevel τ y = 2 ∧ P.coilLevel τ z = 3) ∨
    (P.half τ y = f A ∧ P.half τ z = f C ∧ P.coilLevel τ y = 6 ∧ P.coilLevel τ z = 5) := by
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  have oy := P.open_time ht my
  have oz := P.open_time ht mz
  have y1 : ¬ stamp (P.history τ y) 1 := fun e => nomatch
    ((oy 0 (by decide)).2.mpr y0).symm.trans e
  have y3 := not_or.mp (mt (P.fifth_bc ht my).mpr ad)
  have y03 : ¬ stamp (P.history τ y) 0 := fun h => nomatch y0.symm.trans h
  have z03 : ¬ stamp (P.history τ z) 0 := fun h => nomatch z0.symm.trans h
  have y6 : ¬ stamp (P.history τ y) 6 := fun h => (oy.gap 6 (by decide) h).2 y8
  have y7 : ¬ stamp (P.history τ y) 7 := fun h => (oy.gap 7 (by decide) h).1 y8
  have z7 : ¬ stamp (P.history τ z) 7 := fun h => (oz.gap 7 (by decide) h).2 z9
  have cov0 := open_cover oy oz (P.time_ne ht yz) 0 (by decide)
  change (stamp (P.history τ y) 0 ∨ stamp (P.history τ y) 1 ∨ stamp (P.history τ y) 2) ∨
    stamp (P.history τ z) 0 ∨ stamp (P.history τ z) 1 ∨ stamp (P.history τ z) 2 at cov0
  have cov5 := open_cover oy oz (P.time_ne ht yz) 5 (by decide)
  change (stamp (P.history τ y) 5 ∨ stamp (P.history τ y) 6 ∨ stamp (P.history τ y) 7) ∨
    stamp (P.history τ z) 5 ∨ stamp (P.history τ z) 6 ∨ stamp (P.history τ z) 7 at cov5
  have y2no (h : stamp (P.history τ y) 5) := mt (P.hit_four_D ht my h).mpr miss
  rcases (P.fifth_bc ht mz).mp bc with z3|z4
  · have z1 : ¬ stamp (P.history τ z) 1 := fun h => (oz.gap 1 (by decide) h).2 z3
    have z2 : ¬ stamp (P.history τ z) 2 := fun h => (oz.gap 2 (by decide) h).1 z3
    have z5 : ¬ stamp (P.history τ z) 5 := (oz.gap 3 (by decide) z3).2
    have y2 : stamp (P.history τ y) 2 := by grind only
    have y5 : ¬ stamp (P.history τ y) 5 := fun h => y2no h y2
    have a5 := (open_a oy 3 (by decide)).mpr (not_or.mpr ⟨y3.1,not_or.mpr ⟨y3.2,y5⟩⟩)
    have c5 := (oz.marks 3 (by decide)).1.mpr z3
    right
    refine ⟨(P.five_color_at ht my).symm.trans (congrArg f a5),
      (P.five_color_at ht mz).symm.trans (congrArg f c5),?_,?_⟩
    · simp [Setup.coilLevel,innerLevel,y0,evenLevel,y3.1,y2,y5]
    · simp [Setup.coilLevel,innerLevel,z0,oddLevel,z2,z3,z5]
  · have z2 : ¬ stamp (P.history τ z) 2 := fun h => (oz.gap 2 (by decide) h).2 z4
    have z3 : ¬ stamp (P.history τ z) 3 := fun h => (oz.gap 3 (by decide) h).1 z4
    have z5 : ¬ stamp (P.history τ z) 5 := (oz.gap 4 (by decide) z4).1
    have z6 : ¬ stamp (P.history τ z) 6 := (oz.gap 4 (by decide) z4).2
    have y5 : stamp (P.history τ y) 5 := by grind only
    have b5 := (oz.marks 3 (by decide)).2.mpr z4
    left
    refine ⟨(P.five_color_at ht my).symm.trans (congrArg f y5),
      (P.five_color_at ht mz).symm.trans (congrArg f b5),?_,?_⟩
    · simp [Setup.coilLevel,innerLevel,y0,evenLevel,y3.1,y2no y5,y5]
    · simp [Setup.coilLevel,innerLevel,z0,oddLevel,z2,z3,z5]

theorem Setup.swap_seven_nine (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (zy : P.innerStep fs σ i z y) (zw : P.innerStep fs σ i z w)
    (hy : P.coilLevel σ y = 7) (hz : P.coilLevel σ z = 8) (hw : P.coilLevel σ w = 9) :
    P.half τ w = f D ∧ P.coilLevel τ w = 4 ∧
    ((P.half τ y = f D ∧ P.half τ z = f B ∧ P.coilLevel τ y = 2 ∧ P.coilLevel τ z = 3) ∨
     (P.half τ y = f A ∧ P.half τ z = f C ∧ P.coilLevel τ y = 6 ∧ P.coilLevel τ z = 5)) := by
  obtain ⟨yd,zb,_,miss,hit,_,_,lock⟩ := P.split_seven_nine hs surface go zy zw hy hz hw
  obtain ⟨_,_,_,_,ey,_⟩ := P.inner_triangle surface zy
  obtain ⟨_,_,_,_,ew,_⟩ := P.inner_triangle surface zw
  obtain ⟨mz,my⟩ := P.finite.2 _ _ ey
  have mw := (P.finite.2 _ _ ew).2
  obtain ⟨zB,yC,wC,_⟩ := P.start_arms hs surface go zy zw (.inr hz) (.inr hy) (.inr hw)
  have ne {u} (m : P.owner u = some i) : P.start σ u ≠ P.start τ u :=
    mt (P.bit_eq (P.owner_tag m).2).mp diff
  have ch {u} (m : P.owner u = some i) (old : P.start σ u = f C) :
      P.history τ u 0 = B := P.chart.separate ((P.history_ink ht 0 (by decide) u).trans
    ((P.start_inside m τ).resolve_right (fun h => ne m (old.trans h.symm))))
  have y0 := ch zy.2.1 yC
  have w0 := ch zw.2.1 wC
  have z0 : P.history τ z 0 = C := P.chart.separate ((P.history_ink ht 0 (by decide) z).trans
    ((P.start_inside zy.1 τ).resolve_left (fun h => ne zy.1 (zB.trans h.symm))))
  have w5 : stamp (P.history τ w) 5 := P.chart.separate ((P.five_color_at ht mw).trans (lock τ ht))
  have w2 := (P.hit_four_D ht mw w5).mp ((P.half_hit hs ht mw).mp hit)
  have w3 : ¬ stamp (P.history τ w) 3 := ((P.open_time ht mw).gap 2 (by decide) w2).1
  refine ⟨lock τ ht,by simp [Setup.coilLevel,innerLevel,w0,evenLevel,w3,w2,w5],?_⟩
  have y8 := ((P.seam_ends ht zy.2.1 go' my).resolve_right
    (fun h => nomatch y0.symm.trans h.1)).2
  have z9 := ((P.seam_ends ht zy.1 go' mz).resolve_left
    (fun h => nomatch z0.symm.trans h.1)).2
  have ad : mask (P.half τ) y ≠ (f B).1 := by
    rw [P.half_mask ht hs]
    intro e
    rcases Fixed.two_in_one_bit (f B) (f C) (P.half σ y) (fun h => nomatch P.chart.separate h)
      P.pair e with k|k <;> exact nomatch P.chart.separate (yd.symm.trans k)
  have bc : mask (P.half τ) z = (f B).1 := by
    rw [P.half_mask ht hs]
    exact congrArg Prod.fst zb
  exact P.quiet_swap ht ((cut G v).symm ey) y0 y8 z0 z9 ad bc (mt (P.half_hit ht hs my).mp miss)

end Xinghan.Joint
