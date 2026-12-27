import ThirteenBatch
import ThirteenAdvance

/-! 将两批实际五步轨迹放回同一张面。 -/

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
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}


def Panel.bothSteps (P : Panel G v x l f c) (Q : Panel G v x l f c') (φ ψ : α → Bits G v x l c)
    (χ : α → Bits G v x l c') :=
  P.batch Q φ χ ∧ Q.batch P χ ψ ∧ ∀ a, Q.part χ a = Q.frame a

def Panel.gate (P : Panel G v x l f c) (Q : Panel G v x l f c') (φ ψ : α → Bits G v x l c)
    (a : V) : Gate :=
  ⟨(P.frame a).columns (P.part φ a) (P.part ψ a),Q.frame a⟩

def Panel.compatible (P : Panel G v x l f c) (φ ψ : α → Bits G v x l c) :=
  ∀ a ∈ l, ((P.frame a).columns (P.part φ a) (P.part ψ a)).overlap

variable [Nonempty α]

theorem Panel.gate_out (P : Panel G v x l f c) (φ ψ : α → Bits G v x l c) (a : V) :
    let u := (P.frame a).columns (P.part φ a) (P.part ψ a)
    (u.atD ↔ (P.part φ a).d) ∧ (u.nonD ↔ (P.part φ a).nonD) ∧
    (u.ac ↔ (P.part φ a).ac) ∧ (u.bd ↔ (P.part φ a).bd) :=
  let k := Frame.columns_out (n := P.part ψ a) (P.frame_good a) (P.part_sub φ a)
  ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1⟩

theorem Panel.gate_in (P : Panel G v x l f c) (φ ψ : α → Bits G v x l c) (a : V) :
    let u := (P.frame a).columns (P.part φ a) (P.part ψ a)
    (u.prevC ↔ (P.lastPart ψ a).prevC) ∧ (u.prevNonC ↔ (P.lastPart ψ a).prevNonC) ∧
    (u.prevBC ↔ (P.lastPart ψ a).prevBC) ∧ (u.prevAD ↔ (P.lastPart ψ a).prevAD) :=
  let k := Frame.columns_back (k := P.part φ a) (P.frame_good a) (P.part_sub ψ a)
  ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1⟩

theorem Panel.gate_mid (Q : Panel G v x l f c') (h : ∀ a, Q.part χ a = Q.frame a) (a : V) :
    ((Q.lastPart χ a).prevC ↔ (Q.frame a).prevC) ∧
    ((Q.lastPart χ a).prevNonC ↔ (Q.frame a).prevNonC) ∧
    ((Q.lastPart χ a).prevBC ↔ (Q.frame a).prevBC) ∧
    ((Q.lastPart χ a).prevAD ↔ (Q.frame a).prevAD) := by
  have root := Frame.tint_root _ _ (Q.frame_good a) (Q.part_sub χ a)
  rw [h a] at root
  unfold lastPart
  simp only [Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,root,h a]
  simp only [Frame.bc,Frame.tint,and_true]

theorem Panel.gate_good (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.bothSteps Q φ ψ χ) (ok : P.compatible φ ψ) (m : a ∈ l) :
    (P.gate Q φ ψ a).good := by
  have fo := P.batch_disjoint (Q := Q) bad h.1 m
  have ba := Q.batch_disjoint (Q := P) bad h.2.1 m
  obtain ⟨ma,mb,_⟩ := Q.gate_mid h.2.2 a
  obtain ⟨fa,fb,_⟩ := P.gate_out φ ψ a
  obtain ⟨ra,rb,_⟩ := P.gate_in φ ψ a
  simp only [Frame.disjoint,ma,mb,h.2.2 a] at fo ba
  refine ⟨ok a m,Q.frame_good a,?_⟩
  simp only [gate,fa,fb,ra,rb]
  exact ⟨fo.1,fo.2,ba⟩

theorem Panel.gate_next (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.bothSteps Q φ ψ χ) (e : (cut G v).edge a b) :
    (P.gate Q φ ψ a).next (P.gate Q φ ψ b) := by
  have fo := P.batch_exclude (Q := Q) bad h.1 e
  have ba := Q.batch_exclude (Q := P) bad h.2.1 e
  obtain ⟨_,_,ma,mb⟩ := Q.gate_mid h.2.2 a
  obtain ⟨_,_,mc,md⟩ := Q.gate_mid h.2.2 b
  obtain ⟨_,_,fa,fb⟩ := P.gate_out φ ψ a
  obtain ⟨_,_,fc,fd⟩ := P.gate_out φ ψ b
  obtain ⟨_,_,ra,rb⟩ := P.gate_in φ ψ a
  obtain ⟨_,_,rc,rd⟩ := P.gate_in φ ψ b
  simp only [Frame.exclude,ma,mb,mc,md,h.2.2 a,h.2.2 b] at fo ba
  refine ⟨Frame.link_cols (P.frame_good a) (P.frame_good b) (P.part_sub φ a) (P.part_sub ψ a)
    (P.part_sub φ b) (P.part_sub ψ b) (P.part_link φ e) (P.part_link ψ e) (P.frame_link e),
    Q.frame_link e,?_⟩
  simp only [gate,fa,fb,fc,fd,ra,rb,rc,rd]
  exact ⟨fo.1,fo.2,ba⟩

theorem Panel.gate_step (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.bothSteps Q φ ψ χ) (ok : P.compatible φ ψ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.gate Q φ ψ a).step (P.gate Q φ ψ b) (P.gate Q φ ψ d) := by
  refine ⟨P.gate_good (Q := Q) bad h ok (P.finite.2 _ _ ab).1,P.gate_next (Q := Q) bad h ab,
    P.gate_next (Q := Q) bad h ((cut G v).symm ab),?_⟩
  have fo := P.batch_witness (Q := Q) bad h.1 ab bd da
  have ba := Q.batch_witness (Q := P) bad h.2.1 ab bd da
  obtain ⟨ma,_,_⟩ := Q.gate_mid h.2.2 a
  obtain ⟨mb,_,_⟩ := Q.gate_mid h.2.2 b
  obtain ⟨md,me,_⟩ := Q.gate_mid h.2.2 d
  obtain ⟨fa,_,_⟩ := P.gate_out φ ψ a
  obtain ⟨fb,_,_⟩ := P.gate_out φ ψ b
  obtain ⟨fd,fe,_⟩ := P.gate_out φ ψ d
  obtain ⟨ra,_,_⟩ := P.gate_in φ ψ a
  obtain ⟨rb,_,_⟩ := P.gate_in φ ψ b
  obtain ⟨rd,re,_⟩ := P.gate_in φ ψ d
  simp only [ma,mb,md,me] at fo
  simp only [h.2.2] at ba
  simp only [Gate.third,gate,fa,fb,fd,fe,ra,rb,rd,re]
  exact ⟨fo,ba⟩

theorem Panel.gate_triangle (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.bothSteps Q φ ψ χ) (ok : P.compatible φ ψ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.gate Q φ ψ a).triangle (P.gate Q φ ψ b) (P.gate Q φ ψ d) := by
  refine ⟨P.gate_step (Q := Q) bad h ok ab bd da,P.gate_step (Q := Q) bad h ok bd da ab,
    P.gate_step (Q := Q) bad h ok da ab bd,?_,Q.frame_mixed ab bd da⟩
  have m := P.frame_mixed ab bd da
  have g := P.frame_good a
  have j := P.frame_good b
  have k := P.frame_good d
  change Window.mixed ((P.frame a).columns _ _) ((P.frame b).columns _ _) ((P.frame d).columns _ _)
  simp only [Frame.mixed,Window.mixed,Frame.columns,Frame.good] at *
  grind only

end Xinghan.Joint
