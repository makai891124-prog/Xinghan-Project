import ElevenResidual

/-!
# 两个相反方向共用的扇面符号
第零级中心允许没有发生入口事件。其周围时刻二的 D 仍恰好等于第五时刻的 AD 分组。
-/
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


def Setup.faith (P : Setup G v x l f c) (σ : Bits G v x l c) (y : V) :=
  P.start σ y = f C ↔ ¬ stamp (P.history σ y) 2

def Setup.pole (P : Setup G v x l f c) (σ : Bits G v x l c) (d : V) :=
  stamp (P.history σ d) 0 ∧ ¬ stamp (P.history σ d) 7 ∧ mask (P.half σ) d ≠ (f B).1

theorem Setup.pole_mark (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c d ≠ (f B).1) (d₀ : stamp (P.history σ d) 0)
    (low : mask (P.half σ) d ≠ (f B).1) (dy : (cut G v).edge d y) :
    mask (P.half σ) y = (f B).1 ↔ ¬ stamp (P.history σ y) 2 := by
  obtain ⟨md,my⟩ := P.finite.2 _ _ dy
  rw [P.fifth_bc hs my]
  have oy := P.open_time hs my
  refine ⟨fun a b => (not_or.mpr (oy.gap 2 (by decide) b)) a,?_⟩
  intro n
  apply byContradiction
  intro bad
  have d2 := ((P.ad_clock hs ad md).1.sparse 0 d₀).2
  have off := mt (P.fifth_bc hs md).mpr low
  have da := (open_a (P.open_time hs md) 2 (by decide)).mpr (not_or.mpr ⟨d2,off⟩)
  have ya := (open_a oy 2 (by decide)).mpr (not_or.mpr ⟨n,bad⟩)
  exact P.hist_ne hs dy 4 (da.trans ya.symm)

theorem Setup.pole_six (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ad : mask c d ≠ (f B).1) (pole : P.pole σ d)
    (my : P.owner y = some i) (dy : (cut G v).edge d y)
    (y4 : stamp (P.history σ y) 4) : stamp (P.history σ d) 6 := by
  obtain ⟨md,m⟩ := P.finite.2 _ _ dy
  have oy := P.open_time hs m
  have ⟨dc,davoid⟩ := P.ad_clock hs ad md
  have d3 := (not_or.mp (mt (P.fifth_bc hs md).mpr pole.2.2)).1
  have da := (open_a (P.open_time hs md) 1 (by decide)).mpr
    (not_or.mpr ⟨(dc.sparse 0 pole.1).1,not_or.mpr ⟨(dc.sparse 0 pole.1).2,d3⟩⟩)
  have y1 : stamp (P.history σ y) 1 := by
    apply byContradiction
    intro n
    have ya := (open_a oy 1 (by decide)).mpr (not_or.mpr ⟨n,not_or.mpr
      ⟨fun t => (oy.gap 2 (by decide) t).2 y4,fun t => (oy.gap 3 (by decide) t).1 y4⟩⟩)
    exact P.hist_ne hs dy 3 (da.trans ya.symm)
  have y9 := (P.seam_ends hs my go m).resolve_left
    (fun h => nomatch ((oy 0 (by decide)).2.mpr h.1).symm.trans y1)
  have ya := (open_a oy 6 (by decide)).mpr (not_or.mpr ⟨(oy.gap 4 (by decide) y4).2,not_or.mpr
    ⟨fun t => (oy.gap 7 (by decide) t).2 y9.2,fun t => nomatch ((oy 8 (by decide)).1.mpr t).symm.trans y9.2⟩⟩)
  apply byContradiction
  intro n
  have d8 := (open_a (P.open_time hs md) 6 (by decide)).mpr (not_or.mpr
    ⟨n,not_or.mpr ⟨pole.2.1,davoid.1⟩⟩)
  exact P.hist_ne hs dy 8 (d8.trans ya.symm)

theorem Setup.pole_transfer (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ad : mask c d ≠ (f B).1) (pole : P.pole σ d)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (dy : (cut G v).edge d y) (dz : (cut G v).edge d z) (zy : (cut G v).edge z y) :
    P.faith σ y ↔ P.faith σ z := by
  have ne : P.start σ z ≠ P.start σ y :=
    (valid (pin := lanePin x l) P.proper σ).1 _ _ zy
  have cy := P.start_inside my σ
  have cz := P.start_inside mz σ
  have no2 : stamp (P.history σ z) 2 → ¬ stamp (P.history σ y) 2 :=
    fun a b => P.hist_ne hs zy 2 (Eq.trans a (Eq.symm b))
  have one : stamp (P.history σ z) 2 ∨ stamp (P.history σ y) 2 := by
    apply byContradiction
    intro off
    have ⟨nz,ny⟩ := not_or.mp off
    have by' := (P.pole_mark hs ad pole.1 pole.2.2 dy).mpr ny
    have bz := (P.pole_mark hs ad pole.1 pole.2.2 dz).mpr nz
    have d6 : stamp (P.history σ d) 6 := by
      rcases (P.fifth_bc hs (P.finite.2 _ _ dy).2).mp by' with r|r
      · rcases (P.fifth_bc hs (P.finite.2 _ _ dz).2).mp bz with t|t
        · exact (P.hist_ne hs zy 3 (Eq.trans t (Eq.symm r))).elim
        · exact P.pole_six hs go ad pole mz dz t
      · exact P.pole_six hs go ad pole my dy r
    have hit : ∀ w, P.owner w = some i → (cut G v).edge d w → mask (P.half σ) w = (f B).1 →
        P.history σ w 7 = A := by
      intro w mw dw bw
      have m := (P.finite.2 _ _ dw).2
      have ow := P.open_time hs m
      apply (open_a ow 5 (by decide)).mpr
      refine not_or.mpr ⟨?_,not_or.mpr ⟨fun e => P.hist_ne hs dw 6 (Eq.trans d6 (Eq.symm e)),?_⟩⟩
      · rcases (P.fifth_bc hs m).mp bw with t|t
        · exact (ow.gap 3 (by decide) t).2
        · exact (ow.gap 4 (by decide) t).1
      · intro k
        rcases P.seam_ends hs mw go m with ⟨_,e⟩|⟨_,e⟩
        · exact (ow.gap 7 (by decide) k).1 e
        · exact (ow.gap 7 (by decide) k).2 e
    exact P.hist_ne hs zy 7 ((hit z mz dz bz).trans (hit y my dy by').symm)
  unfold Setup.faith
  grind only

theorem Setup.one_transfer (P : Setup G v x l f c) (hs : P.live σ)
    (b1 : stamp (P.history σ b) 1) (my : P.owner y = some i) (mz : P.owner z = some i)
    (by' : (cut G v).edge b y) (bz : (cut G v).edge b z) (zy : (cut G v).edge z y) :
    P.faith σ y ↔ P.faith σ z := by
  have cy := P.start_inside my σ
  have cz := P.start_inside mz σ
  have ne : P.start σ z ≠ P.start σ y := (valid (pin := lanePin x l) P.proper σ).1 _ _ zy
  have ay := P.adjacent_alternates hs b1 by' my
  have az := P.adjacent_alternates hs b1 bz mz
  have q := P.hist_ne hs zy 2
  unfold Setup.faith stamp at *
  grind only

end Xinghan.Joint
