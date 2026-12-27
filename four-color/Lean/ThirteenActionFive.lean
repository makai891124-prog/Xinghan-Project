import ThirteenOuterSignal

/-! 把外项事件在反向初值下的禁令缩短到前五步。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Fixed (Stuck5 runRole run5 paletteAt)

theorem low_at_four {a b d e : Ink} (ab : Ten.Follows a b) (bd : Ten.Follows b d)
    (de : Ten.Follows d e) (na : a ≠ D) (nb : e ≠ B) (nc : e ≠ C) : d = A := by
  unfold Ten.Follows at *
  cases k : d <;> grind only

theorem Setup.five_low_clash (P : Setup G v x l f c)
    (hs : Stuck5 G v x f (P.start σ))
    (dy : (cut G v).edge d y) (dd : P.start σ d = f D) (cy : P.start σ y = f C)
    (reach : runHit G v x f (P.start σ) 0 y)
    (ld : mask (P.half σ) d ≠ (f B).1) (ly : mask (P.half σ) y ≠ (f B).1) : False := by
  let R := runRole G v x f (P.start σ)
  have ok := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart ok.2.1
  have step := Fixed.role5_step P.wheel ok.1 ch hs
  have val := Fixed.role5_spec P.wheel ok.1 ch hs
  have start (a) : f (R 0 a) = P.start σ a := val 0 (by decide) a
  have read {u} (m : u ∈ l) (ad : mask (P.half σ) u ≠ (f B).1)
      (k : R 2 u ≠ D) : R 4 u = A := by
    rw [mask,Setup.half,Fixed.back5,ite_eq_left m] at ad
    apply low_at_four (Ten.links (step u 2 (by decide))) (Ten.links (step u 3 (by decide)))
      (Ten.links (step u 4 (by decide))) k
    · exact fun h => ad (congrArg (fun t => (f t).1) h)
    · exact fun h => ad ((congrArg (fun t => (f t).1) h).trans P.pair.symm)
  have d0 := P.chart.separate ((start d).trans dd)
  have y0 := P.chart.separate ((start y).trans cy)
  have y1 : R 1 y = D := by
    rcases Roles.touched (step y 0 (by decide)) reach with h|h
    · exact nomatch y0.symm.trans h.1
    exact h.2
  have d1 := (Ten.links (step d 0 (by decide))).1.mpr d0
  have d2 := (Ten.links (step d 1 (by decide))).2.mpr d1
  have y2 := (Ten.links (step y 1 (by decide))).1.mpr y1
  obtain ⟨md,my⟩ := P.finite.2 _ _ dy
  have same := (read md ld (fun k => nomatch d2.symm.trans k)).trans
    (read my ly (fun k => nomatch y2.symm.trans k)).symm
  exact Fixed.run5_good ok.1 x f 4 d y dy ((val 4 (by decide) d).symm.trans
    ((congrArg (paletteAt f 4) same).trans (val 4 (by decide) y)))

/-- 任一新行只要前五次受阻且同一入口接到 p，就已确定 i 的初值。
    入口初色 A 迫使相邻 AD 点初色 D，故连其他 AD 位也无须冻结。 -/
theorem Setup.action_forces (P : Setup G v x l f c)
    (hs : P.live σ) (ht : Stuck5 G v x f (P.start τ))
    (diff : σ i ≠ τ i)
    (act : P.acts σ i b) : ¬ runHit G v x f (P.start τ) 0 b := by
  rintro reach
  obtain ⟨d,bd,ev⟩ := act
  have db := P.collar_symm bd
  obtain ⟨y,my,yb,dy⟩ := bd.2.2.2
  have a := (P.ad_two bd.1 τ).resolve_right (fun h => by
    rcases reach.ends with t|t <;> exact nomatch P.chart.separate (h.symm.trans t))
  have t0 := (P.ad_two db.1 τ).resolve_left (fun h =>
    (valid (pin := lanePin x l) P.proper τ).1 b d bd.2.2.1 (a.trans h.symm))
  have ad := ((P.center_iff hs db).mp (P.event_center hs bd ev)).2
  have bc := (P.mid_bit hs bd).mp (.inl ev.2.2.2)
  have old := P.event_marks_inside hs bd ev my yb dy
  rw [P.same_after_five hs.1 ht] at ad bc old
  have ne : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  rcases P.start_inside my τ with bz|cz
  · have high := old.mp ((P.start_inside my σ).resolve_left (fun e => ne (e.trans bz.symm)))
    exact P.five_clash ht ((cut G v).symm yb) a bz reach bc high
  · have low := mt old.mpr (fun e => ne (e.trans cz.symm))
    exact P.five_low_clash ht dy t0 cz (reach.step (.inr yb) (.inr cz)) ad low

theorem Setup.action_five (P : Setup G v x l f c)
    (hs : P.live σ) (ht : Stuck5 G v x f (P.start τ))
    (_same : Frozen P.bc ρ σ) (_same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (act : P.acts σ i b) : ¬ runHit G v x f (P.start τ) 0 b := P.action_forces hs ht diff act

end Xinghan.Joint
