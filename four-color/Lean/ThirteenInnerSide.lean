import ThirteenInnerAD

/-! 内侧第三点可以来自控制位，也可以来自固定 AD 分量。 -/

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
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

def Panel.inward (P : Panel G v x l f c) (j : K G v x l c) (d : V) :=
  (P.onBit j d ∧ ¬P.rSide d) ∨ ((P.frame d).anchoredAD ∧ P.rSide d)

theorem Panel.inside_split (P : Panel G v x l f c)
    (j : K G v x l c) (h : (P.frame d).ad) :
    (P.focus j d ∧ ¬P.inward j d) ∨ (P.inward j d ∧ ¬P.focus j d) ∨
    (¬P.focus j d ∧ ¬P.inward j d ∧ ¬P.onBit j d ∧ (P.frame d).freeAD) := by
  have off := P.anchor_off (d := d) (j := j)
  simp only [focus,inward,Frame.anchoredAD,Frame.freeAD] at *
  grind only

theorem Panel.inward_stable (P : Panel G v x l f c) (j : K G v x l c)
    (ab : (cut G v).edge a b) (ad : (P.frame a).ad) (bd : (P.frame b).ad) :
    P.inward j a ↔ P.inward j b := by
  have hd := P.frame_ad.mp ad
  have he := P.frame_ad.mp bd
  have o : mask c a = mask c b := by
    cases i : mask c a <;> cases h : mask c b <;> cases l : (f B).1 <;> grind only
  have e : Reach (cut G v).edge c a b := (here _ _ _).step (.inl ⟨ab,o⟩) trivial
  have eq : P.onBit j a ↔ P.onBit j b := by unfold onBit; rw [tag_eq (lanePin x l) e]
  have z := P.frame_link ab
  have same := z.1 ad bd
  have side : P.rSide a ↔ P.rSide b := z.2.2 (.inl ad) (.inl bd)
  simp only [inward,Frame.anchoredAD,eq,side,ad,bd,same.1,same.2]
  grind only

theorem Panel.next_wall (P : Panel G v x l f c) (wall : P.wallBC j k)
    (t : P.onBit k a) (off : ¬P.onBit k b) (e : (cut G v).edge a b) :
    (P.frame b).ad := by
  apply (P.frame_good b).mpr
  intro m
  have f := P.frame_bc.mp (show (P.frame a).bc from .inl (wall.2.2 a t).1)
  have w : Reach (cut G v).edge c a b :=
    (here _ _ _).step (.inl ⟨e,f.trans (P.frame_bc.mp m).symm⟩) trivial
  exact off ((tag_eq (lanePin x l) w).symm.trans t)

end Xinghan.Joint
