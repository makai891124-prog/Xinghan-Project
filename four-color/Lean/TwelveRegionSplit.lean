import TwelveRegionBoth

/-!
# 第七层和第九层的 AD 分离

第九层在时刻 4 被命中，故有第五时刻的 AD 路通向 r，颜色在所有
受阻记录中锁定。第七层在时刻 4 未被命中，不能用这样的路到达第九层。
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

theorem Setup.hit_four_D (P : Setup G v x l f c) (hs : P.live σ) (m : y ∈ l)
    (five : stamp (P.history σ y) 5) :
    runHit G v x f (P.start σ) 4 y ↔ stamp (P.history σ y) 2 := by
  have step := P.step_four hs m
  have c4 : P.history σ y 4 = C ↔ stamp (P.history σ y) 2 :=
    ((P.open_time hs m).marks 2 (by decide)).1
  constructor
  · intro h
    rcases Roles.touched step h with ⟨_,f⟩|⟨c,_⟩
    · exact nomatch f.symm.trans five
    · exact c4.mp c
  · exact fun h => (ac_transition step (.inr (c4.mpr h))).mpr (iff_of_true (c4.mpr h) five)

theorem Setup.hit_four_reach (P : Setup G v x l f c) (hs : P.live σ)
    (hit : runHit G v x f (P.start σ) 4 w) :
    Reach (cut G v).edge (P.half σ) (x r) w := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have walk : Walk (cut G v).edge (fun z => z ∈ l ∧ mask (P.half σ) z ≠ (f B).1) (x r) w :=
    (last_support P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2.1) P.pair hs.1).mp hit
  clear hit
  induction walk with
  | start => exact here _ _ _
  | step path edge on' ih =>
    exact ih.step (.inl ⟨Reduction.undirect edge,
      (Bool.eq_not_of_ne path.ends.2).trans (Bool.eq_not_of_ne on'.2).symm⟩) trivial

theorem Setup.split_seven_nine (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (zy : P.innerStep fs σ i z y) (zw : P.innerStep fs σ i z w)
    (hy : P.coilLevel σ y = 7) (hz : P.coilLevel σ z = 8) (hw : P.coilLevel σ w = 9) :
    P.half σ y = f D ∧ P.half σ z = f B ∧ P.half σ w = f D ∧
    ¬ runHit G v x f (P.start σ) 4 y ∧ runHit G v x f (P.start σ) 4 w ∧
    Reach (cut G v).edge (P.half σ) (x r) w ∧
    ¬ Reach (cut G v).edge (P.half σ) w y ∧
    ∀ τ, P.live τ → P.half τ w = f D := by
  obtain ⟨_,_,_,_,ey,_⟩ := P.inner_triangle surface zy
  obtain ⟨_,_,_,_,ew,_⟩ := P.inner_triangle surface zw
  obtain ⟨mz,my⟩ := P.finite.2 _ _ ey
  have mw := (P.finite.2 _ _ ew).2
  obtain ⟨zb,yc,wc,_⟩ := P.start_arms hs surface go zy zw (.inr hz) (.inr hy) (.inr hw)
  have y0 := P.chart.separate ((P.history_ink hs 0 (by decide) y).trans yc)
  have w0 := P.chart.separate ((P.history_ink hs 0 (by decide) w).trans wc)
  simp [Setup.coilLevel,innerLevel,y0,w0,oddLevel] at hy hw
  have y5 : stamp (P.history σ y) 5 := by grind only
  have w5 : stamp (P.history σ w) 5 := by grind only
  have yd : P.half σ y = f D := (P.five_color_at hs my).symm.trans (congrArg f y5)
  have wd : P.half σ w = f D := (P.five_color_at hs mw).symm.trans (congrArg f w5)
  have lock := (P.forced_middle hs surface go zy (.inr ⟨hz,.inl (by
    simpa [Setup.coilLevel,innerLevel,y0,oddLevel] using hy)⟩)).1
  have oldB := (P.cut_color hs lock).resolve_right (fun d => P.hist_ne hs ey 5
    (P.chart.separate (((P.five_color_at hs mz).trans d).trans (congrArg f y5).symm)))
  have miss : ¬ runHit G v x f (P.start σ) 4 y := mt (P.hit_four_D hs my y5).mp (by grind only)
  have hit := (P.hit_four_D hs mw w5).mpr (by grind only)
  have path := P.hit_four_reach hs hit
  have mark : tag (cut G v).edge (lanePin x l) (P.half σ) w = none :=
    (tag_eq (lanePin x l) path).symm.trans (tag_pin _ _ (.inr ⟨r,rfl⟩))
  exact ⟨yd,oldB,wd,miss,hit,path,fun way => miss (P.follow_hit hs way hit),
    fun _ ht => (P.half_static hs ht mark).trans wd⟩

end Xinghan.Joint
