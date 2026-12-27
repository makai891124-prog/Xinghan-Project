import TwelveRegion

/-!
# 同一顶点在起点与第五时刻均是 BD 路的必经点

层级 2 的两侧分别走向 1 和 3，层级 8 的两侧分别走向 9 和 7。
这两种转接在时刻零均将 AC 两根接到同一顶点的两个邻点，
在时刻五又由两类面的第三点把同一顶点锁住。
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

theorem Setup.first_c_hit (P : Setup G v x l f c) (hs : P.live σ)
    (h : P.history σ y 0 = C) :
    runHit G v x f (P.start σ) 0 y ↔ stamp (P.history σ y) 1 := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have step : Roles.Step (P.history σ y 0) (P.history σ y 1) (runHit G v x f (P.start σ) 0 y) :=
    Fixed.role5_step P.wheel ok.1 (Twin.chart_of_same P.chart ok.2.1) hs.1 y 0 (by decide)
  rw [ac_transition step (.inr h)]
  exact ⟨fun k => k.mp h,fun k => iff_of_true h k⟩

theorem Setup.start_arms (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (yz : P.innerStep fs σ i y z) (yw : P.innerStep fs σ i y w)
    (hy : P.coilLevel σ y = 2 ∨ P.coilLevel σ y = 8)
    (hz : P.coilLevel σ z = 3 ∨ P.coilLevel σ z = 7)
    (hw : P.coilLevel σ w = 1 ∨ P.coilLevel σ w = 9) :
    P.start σ y = f B ∧ P.start σ z = f C ∧ P.start σ w = f C ∧
    Link (cut G v).edge (P.start σ) (f A) (f C) (x p) z ∧
    Link (cut G v).edge (P.start σ) (f A) (f C) (x s) w ∧ P.mustPass σ y := by
  obtain ⟨_,_,_,_,ez,_⟩ := P.inner_triangle surface yz
  obtain ⟨_,_,_,_,ew,_⟩ := P.inner_triangle surface yw
  obtain ⟨my,mz⟩ := P.finite.2 _ _ ez
  have mw := (P.finite.2 _ _ ew).2
  have y0 : P.history σ y 0 = B := by
    rcases P.seam_ends hs yz.1 go my with h|h
    · exact h.1
    simp [Setup.coilLevel,innerLevel,h.1,oddLevel] at hy
    grind only
  have z0 := ((P.seam_ends hs yz.2.1 go mz).resolve_left
    (fun t => P.hist_ne hs ez 0 (y0.trans t.1.symm))).1
  have w0 := ((P.seam_ends hs yw.2.1 go mw).resolve_left
    (fun t => P.hist_ne hs ew 0 (y0.trans t.1.symm))).1
  have yB : P.start σ y = f B := (P.history_ink hs 0 (by decide) y).symm.trans (congrArg f y0)
  have zC : P.start σ z = f C := (P.history_ink hs 0 (by decide) z).symm.trans (congrArg f z0)
  have wC : P.start σ w = f C := (P.history_ink hs 0 (by decide) w).symm.trans (congrArg f w0)
  have y1 : ¬ stamp (P.history σ y) 1 := fun e => nomatch
    (((P.open_time hs my 0 (by decide)).2.mpr y0).symm.trans e)
  have cov := open_cover (P.open_time hs my) (P.open_time hs mz) (P.time_ne hs ez) 1 (by decide)
  change (stamp (P.history σ y) 1 ∨ stamp (P.history σ y) 2 ∨ stamp (P.history σ y) 3) ∨
    stamp (P.history σ z) 1 ∨ stamp (P.history σ z) 2 ∨ stamp (P.history σ z) 3 at cov
  simp [Setup.coilLevel,innerLevel,y0,evenLevel] at hy
  simp [Setup.coilLevel,innerLevel,z0,oddLevel] at hz
  simp [Setup.coilLevel,innerLevel,w0,oddLevel] at hw
  have sparse : stamp (P.history σ z) 3 → ¬ stamp (P.history σ z) 5 :=
    fun h => ((P.open_time hs mz).gap 3 (by decide) h).2
  have hit : runHit G v x f (P.start σ) 0 z :=
    (P.first_c_hit hs z0).mpr (by grind only)
  have w2 : stamp (P.history σ w) 2 := by grind only
  have right := P.dual_root hs mw (.inr wC)
    (fun h => ((P.open_time hs mw).gap 1 (by decide) ((P.first_c_hit hs w0).mp h)).1 w2)
  exact ⟨yB,zC,wC,hit,right,P.pinch hit right ((cut G v).symm ez) ew⟩

end Xinghan.Joint
