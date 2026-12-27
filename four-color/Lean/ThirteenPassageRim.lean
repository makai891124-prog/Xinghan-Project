import ThirteenFourColumns

/-! 四列边权在外圈的两个单位来自 s→t 与 t→p。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}
variable {I J H L : Type}
variable {φ : I → Bits G v x l c} {ψ : J → Bits G v x l c}
variable {χ : H → Bits G v x l c'} {ζ : L → Bits G v x l c'}

variable [Nonempty I] [Nonempty J] [Nonempty H] [Nonempty L]

open Xinghan.Shadow.Seat

noncomputable def Passage.index (i j : Passage) : Int :=
  unitOf (i.mark j) - unitOf (j.mark i)

theorem Passage.reverse_index (i j : Passage) : i.index j = -j.index i := by
  unfold index
  omega

noncomputable def Panel.amount (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c)
    (χ : H → Bits G v x l c') (ζ : L → Bits G v x l c') (a b : V) :=
  (P.meetAt Q φ ψ χ ζ a).index (P.meetAt Q φ ψ χ ζ b)

set_option maxHeartbeats 3500000 in
theorem Panel.amount_rim (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.fourColumns Q φ ψ χ ζ) :
    lineSum (P.amount Q φ ψ χ ζ) (border x) = 2 := by
  obtain ⟨σ,hs⟩ := h.2.2.2.1
  obtain ⟨η,ht⟩ := h.2.1.1
  obtain ⟨lp,rp,tp⟩ := P.pin_banks_of_five hs
  obtain ⟨lq,rq,tq⟩ := Q.pin_banks_of_five ht
  have le := P.pin_letter p A (P.chart.read p)
  have re := Q.pin_letter p A (Q.chart.read p)
  have lb := P.pin_letter q B (P.chart.read q)
  have rb := Q.pin_letter q B (Q.chart.read q)
  have lr := P.pin_letter r A (P.chart.read r)
  have rr := Q.pin_letter r A (Q.chart.read r)
  have lc := P.pin_letter s C (P.chart.read s)
  have rc := Q.pin_letter s C (Q.chart.read s)
  have ld := P.pin_letter t D (P.chart.read t)
  have rd := Q.pin_letter t D (Q.chart.read t)
  simp [lineSum,border,amount,meetAt,port,P.part_pin,Q.part_pin,le,re,lb,rb,lr,rr,lc,rc,ld,rd,
    lp,rp,tp,lq,rq,tq,Passage.index,unitOf,Passage.mark,Window.la,Window.lb,Window.lc,Window.ld,
    Window.ra,Window.rd,Window.outA,Window.outD,Window.inA,Window.inD,Window.opened,
    Frame.columns,Frame.ad,Frame.twisted]

omit [Nonempty I] [Nonempty L] in
theorem Panel.full_comparison (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ψ : J → Bits G v x l c) (χ : H → Bits G v x l c') :
    P.dominates Q id ψ χ id := by
  intro a _
  have g := P.part_sub ψ a
  have h := Q.part_sub χ a
  have p := P.frame_good a
  have q := Q.frame_good a
  simp only [port,Window.wideOut,Window.wideIn,Frame.columns,Frame.twisted,part_id,
    Frame.subset,Frame.good,Frame.ad,Frame.bc] at *
  grind only

omit [Nonempty I] [Nonempty J] [Nonempty H] [Nonempty L] in
theorem Panel.arrows (P : Panel G v x l f c) (Q : Panel G v x l f c')
    [Nonempty (P.departure Q)] [Nonempty (Q.departure P)]
    (s : P.representedBy (P.traffic Q)) (t : Q.representedBy (P.arrivals Q)) :
    P.fourColumns Q id (Q.landingCode P) (Q.startCode P) id := by
  refine ⟨P.full_takeoff Q s,?_,Q.actual_takeoff P,Q.actual_land P (P.some_five Q)⟩
  refine ⟨Q.some_five P,fun a => Frame.tint_root _ _ (Q.frame_good a) (Q.part_sub id a),?_⟩
  intro a k
  have read : (Q.lastPart id a).fieldAt k ↔ Q.can a k := by cases k <;> rfl
  exact read.trans (t a k)

end Xinghan.Joint
