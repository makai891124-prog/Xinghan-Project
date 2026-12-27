import ThirteenResponse

/-!
# 两批方向相反的五步轨迹

中间块的来向和去向都逐点覆盖时，另外两列必须有一个顶点不相容。
两批的索引可以彼此独立。这里从未把一批的终点当成另一批的起点。
-/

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


variable {α : Type} {φ ψ : α → Bits G v x l c}

def Panel.streams (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ ψ : α → Bits G v x l c) :=
  P.takeoff Q (P.part φ) ∧ P.land Q Q.frame ∧
  Q.takeoff P Q.frame ∧ Q.land P (P.lastPart ψ)

variable [Nonempty α]

theorem Panel.stream_next (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ ψ : α → Bits G v x l c)
    (e : (cut G v).edge a b)
    (fo : Frame.exclude (P.part φ a) (Q.frame a) (P.part φ b) (Q.frame b))
    (ba : Frame.exclude (Q.frame a) (P.lastPart ψ a) (Q.frame b) (P.lastPart ψ b)) :
    (P.gate Q φ ψ a).next (P.gate Q φ ψ b) := by
  obtain ⟨_,_,fa,fb⟩ := P.gate_out φ ψ a
  obtain ⟨_,_,fc,fd⟩ := P.gate_out φ ψ b
  obtain ⟨_,_,ra,rb⟩ := P.gate_in φ ψ a
  obtain ⟨_,_,rc,rd⟩ := P.gate_in φ ψ b
  refine ⟨Frame.link_cols (P.frame_good a) (P.frame_good b) (P.part_sub φ a) (P.part_sub ψ a)
    (P.part_sub φ b) (P.part_sub ψ b) (P.part_link φ e) (P.part_link ψ e) (P.frame_link e),
    Q.frame_link e,?_⟩
  simp only [gate,fa,fb,fc,fd,ra,rb,rc,rd]
  exact ⟨fo.1,fo.2,ba⟩


theorem Panel.stream_step (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.streams Q φ ψ) (ok : P.compatible φ ψ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.gate Q φ ψ a).step (P.gate Q φ ψ b) (P.gate Q φ ψ d) := by
  have fo := P.first_leg Q h.1 h.2.1 ab bd da
  have ba := Q.first_leg P h.2.2.1 h.2.2.2 ab bd da
  simp only [ViewPair.leg,ViewPair.witness,readPair] at fo ba
  refine ⟨?_,P.stream_next Q φ ψ ab fo.2.1 ba.2.1,
    P.stream_next Q φ ψ ((cut G v).symm ab) fo.2.2.1 ba.2.2.1,?_⟩
  · obtain ⟨fa,fb,_⟩ := P.gate_out φ ψ a
    obtain ⟨ra,rb,_⟩ := P.gate_in φ ψ a
    refine ⟨ok a (P.finite.2 _ _ ab).1,Q.frame_good a,?_⟩
    simp only [gate,fa,fb,ra,rb]
    exact ⟨fo.1.1,fo.1.2,ba.1⟩
  obtain ⟨fa,_,_⟩ := P.gate_out φ ψ a
  obtain ⟨fb,_,_⟩ := P.gate_out φ ψ b
  obtain ⟨fd,fe,_⟩ := P.gate_out φ ψ d
  obtain ⟨ra,_,_⟩ := P.gate_in φ ψ a
  obtain ⟨rb,_,_⟩ := P.gate_in φ ψ b
  obtain ⟨rd,re,_⟩ := P.gate_in φ ψ d
  simp only [Gate.third,gate,fa,fb,fd,fe,ra,rb,rd,re]
  exact ⟨fo.2.2.2,ba.2.2.2⟩

theorem Panel.stream_triangle (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.streams Q φ ψ) (ok : P.compatible φ ψ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.gate Q φ ψ a).triangle (P.gate Q φ ψ b) (P.gate Q φ ψ d) := by
  refine ⟨P.stream_step Q h ok ab bd da,P.stream_step Q h ok bd da ab,
    P.stream_step Q h ok da ab bd,?_,Q.frame_mixed ab bd da⟩
  have m := P.frame_mixed ab bd da
  have g := P.frame_good a
  have j := P.frame_good b
  have k := P.frame_good d
  change Window.mixed ((P.frame a).columns _ _) ((P.frame b).columns _ _) ((P.frame d).columns _ _)
  simp only [Frame.mixed,Window.mixed,Frame.columns,Frame.good] at *
  grind only

theorem Panel.stream_gap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (h : P.streams Q φ ψ) :
    ¬ P.compatible φ ψ := by
  intro ok
  obtain ⟨σ,p⟩ := h.2.2.2.1
  obtain ⟨η,q⟩ := h.2.1.1
  have total := rim (P.balance Q φ ψ) (fun _ _ => Gate.reverse_index _ _) (fun _ _ _ ab bd da =>
    Gate.flat_index (P.stream_triangle Q h ok ab bd da))
  have val := P.balance_rim_of_five Q φ ψ p q
  omega

end Xinghan.Joint
