import ThirteenIncidence
import ThirteenSealAll

/-!
# 同一批中间实现的来向与去向必须在一个顶点处分开

新的边权在 p 到 q 和 t 到 p 上各计一个正单位。这里不需要中间块的
全体实现都有路。只需经过的这一批能在每个顶点见到全部可行色。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} [Nonempty α] {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

noncomputable def Gate.index (i j : Gate) : Int :=
  unitOf (i.mark j) - unitOf (j.mark i)

theorem Gate.reverse_index (i j : Gate) : i.index j = -j.index i := by
  unfold index
  omega

theorem Gate.flat_index {i j k : Gate} (h : i.triangle j k) :
    i.index j + j.index k + k.index i = 0 := by
  have left {i j k : Gate} (g : i.triangle j k) (m : i.mark j) :
      i.index j + j.index k + k.index i = 0 := by
    obtain ⟨t,both,n,l,r⟩ := Gate.advance g m
    rcases t with u|u
    · have v : ¬k.mark j := fun v => both ⟨u,v⟩
      simp [index,unitOf,m,n,l,r,u,v]
    · have v : ¬i.mark k := fun v => both ⟨v,u⟩
      simp [index,unitOf,m,n,l,r,u,v]
  have one {i j k : Gate} (g : i.triangle j k)
      (m : i.mark j ∨ j.mark k ∨ k.mark i) :
      i.index j + j.index k + k.index i = 0 := by
    rcases m with t|t|t
    · exact left g t
    · have := left (Gate.rot g) t
      omega
    · have := left (Gate.rot (Gate.rot g)) t
      omega
  by_cases pos : i.mark j ∨ j.mark k ∨ k.mark i
  · exact one h pos
  by_cases neg : j.mark i ∨ i.mark k ∨ k.mark j
  · have := one (Gate.symm h) neg
    have := reverse_index i j
    have := reverse_index j k
    have := reverse_index k i
    omega
  simp only [not_or] at pos neg
  simp [index,unitOf,pos.1,pos.2.1,pos.2.2,neg.1,neg.2.1,neg.2.2]


theorem Panel.part_pin (P : Panel G v x l f c) (φ : α → Bits G v x l c) (j : Seat) :
    P.part φ (x j) = P.frame (x j) := by
  have get (k : Ink) : (∃ i, P.start (φ i) (x j) = f k) ↔ P.can (x j) k := by
    have obs (ξ) : P.start ξ (x j) = c (x j) :=
      (valid (pin := lanePin x l) P.proper ξ).2.1 _ (.inr ⟨j,rfl⟩)
    let i : α := Classical.choice inferInstance
    exact ⟨fun ⟨k,h⟩ => ⟨φ k,h⟩,fun ⟨k,h⟩ => ⟨i,(obs _).trans ((obs k).symm.trans h)⟩⟩
  exact Frame.expand ⟨get A,get B,get C,get D,Iff.rfl⟩

noncomputable def Panel.balance (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ ψ : α → Bits G v x l c) (a b : V) :=
  (P.gate Q φ ψ a).index (P.gate Q φ ψ b)

set_option maxHeartbeats 1500000 in
theorem Panel.balance_rim_of_five (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ ψ : α → Bits G v x l c) (hs : Fixed.Stuck5 G v x f (P.start σ))
    {η : Bits G v x l c'} (ht : Fixed.Stuck5 G v x f (Q.start η)) :
    lineSum (P.balance Q φ ψ) (border x) = 2 := by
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
  simp [lineSum,border,balance,gate,P.part_pin,le,re,lb,rb,lr,rr,lc,rc,ld,rd,lp,rp,tp,lq,rq,tq,
    Gate.index,unitOf,Gate.mark,Window.la,Window.lb,Window.lc,Window.ld,Window.ra,Window.rd,
    Window.outA,Window.outD,Window.inA,Window.inD,Window.opened,
    Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.columns,Frame.ad,Frame.twisted]

theorem Panel.balance_rim (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ ψ : α → Bits G v x l c) (hs : P.live σ) {η : Bits G v x l c'} (ht : Q.live η) :
    lineSum (P.balance Q φ ψ) (border x) = 2 :=
  P.balance_rim_of_five Q φ ψ hs.1 ht.1

theorem Panel.incompatible (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) (h : P.bothSteps Q φ ψ χ) : ¬ P.compatible φ ψ := by
  intro ok
  have total := rim (P.balance Q φ ψ) (fun a b => Gate.reverse_index _ _) (fun _ _ _ ab bd da =>
    Gate.flat_index (P.gate_triangle (Q := Q) bad h ok ab bd da))
  have val := P.balance_rim Q φ ψ (P.all_live_of_bad bad (fun _ => false))
    (Q.all_live_of_bad bad (fun _ => false))
  omega

end Xinghan.Joint
