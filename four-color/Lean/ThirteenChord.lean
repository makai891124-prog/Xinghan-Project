import ThirteenCutPair

/-! 修正只在边的终点有控制标签时生效。 -/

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


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}

def Panel.nearBit (P : Panel G v x l f c) (j : K G v x l c) (a : V) :=
  P.onBit j a ∨ (P.frame a).ad ∧ ¬P.rSide a

def Panel.adjust (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b : V) :=
  (P.slice Q φ a).correction (P.slice Q φ b) ∧ P.onBit j b

noncomputable def Panel.chord (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b : V) :=
  P.sector Q a b + unitOf (P.adjust Q j φ a b) - unitOf (P.adjust Q j φ b a)

theorem Panel.chord_reverse (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (a b : V) :
    P.chord Q j φ a b = -P.chord Q j φ b a := by
  unfold chord sector
  have := ViewPair.reverse_index (P.see Q a) (P.see Q b)
  omega

theorem Panel.chord_off (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : α → Bits G v x l c) (ha : ¬P.onBit j a) (hb : ¬P.onBit j b) :
    P.chord Q j φ a b = P.sector Q a b := by
  simp [chord,adjust,unitOf,ha,hb]

theorem Panel.chord_rim (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (φ : α → Bits G v x l c) (hs : P.live σ)
    {η : Bits G v x l c'} (ht : Q.live η) :
    lineSum (P.chord Q j φ) (border x) = 2 := by
  have off (a : Seat) : ¬P.onBit j (x a) := by
    unfold onBit
    rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨a,rfl⟩)]
    simp
  have e (a b : Seat) := P.chord_off Q φ (off a) (off b)
  simpa [lineSum,border,e] using P.sector_rim Q hs ht

variable [Nonempty α]

theorem Panel.near_shape (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.cutPair j φ ψ) (m : P.nearBit j a) :
    (P.slice Q φ a).outside ∧ (P.slice Q φ a).restore = P.see Q a ∧
    (P.slice Q φ a).reverseBC = (P.slice Q ψ a).swap := by
  have g := P.frame_good a
  have u := P.part_sub φ a
  have v := P.part_sub ψ a
  have n : ¬(P.frame a).side := m.elim (fun t => (h.1 a t).2) And.right
  have sn : ¬(P.part φ a).side := n
  have tn : ¬(P.part ψ a).side := n
  have k : ((P.frame a).b ∧ (P.frame a).c ∧
        (((P.part φ a).lb ∧ (P.part ψ a).lc) ∨ ((P.part φ a).lc ∧ (P.part ψ a).lb))) ∨
      ((P.frame a).ad ∧ P.part φ a = P.frame a ∧ P.part ψ a = P.frame a) := by
    by_cases t : P.onBit j a
    · have y := (h.1 a t).1
      have no : ¬(P.frame a).ad := fun w => g.mp w y
      have free := P.frame_free.mp (fun e => by unfold onBit at t; rw [t] at e; cases e)
      have two := free.resolve_left (fun z => no (.inl z.1))
      exact .inl ⟨two.1,two.2,P.row_marked h t⟩
    obtain ⟨_,_,_,f₁,f₂⟩ := h.2
    exact .inr ⟨(m.resolve_left t).1,P.row_off f₁ t,P.row_off f₂ t⟩
  have w : ¬((P.part φ a).b ∧ (P.part φ a).c) ∧
      Frame.mk (P.part φ a).a (P.part φ a).bc (P.part φ a).bc
        (P.part φ a).d (P.part φ a).side = P.frame a ∧
      Frame.mk (P.part φ a).a (P.part φ a).c (P.part φ a).b
        (P.part φ a).d (P.part φ a).side = P.part ψ a := by
    simp only [Frame.subset,Frame.good,Frame.lb,Frame.lc,Frame.ad,Frame.bc] at g u v k
    refine ⟨by grind only,?_,?_⟩ <;> symm <;> apply Frame.expand <;>
      try simp only [Frame.bc]
    all_goals grind only
  exact ⟨⟨u.1,Q.frame_good a,sn,w.1⟩,congrArg (fun t => ViewPair.mk t (Q.frame a)) w.2.1,
    congrArg (fun t => ViewPair.mk (Q.frame a) t) w.2.2⟩

theorem Panel.adjust_near (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : α → Bits G v x l c) (a : V) (m : P.nearBit j b) :
    P.adjust Q j φ a b ↔ (P.slice Q φ a).correction (P.slice Q φ b) := by
  refine ⟨And.left,fun t => ⟨t,m.resolve_right ?_⟩⟩
  intro k
  exact (P.frame_good b).mp k.1 (.inr ((P.part_sub φ b).2.2.2.1 t.2.1.1))

theorem Panel.chord_near (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : P.cutPair j φ ψ) (ma : P.nearBit j a) (mb : P.nearBit j b) :
    P.chord Q j φ a b = (P.slice Q φ a).delta (P.slice Q φ b) := by
  rw [chord,sector,ViewPair.delta,(P.near_shape Q h ma).2.1,(P.near_shape Q h mb).2.1,
    propext (P.adjust_near Q φ a mb),propext (P.adjust_near Q φ b ma)]

end Xinghan.Joint
