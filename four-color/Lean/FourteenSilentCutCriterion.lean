import FourteenSilentCutSolve

/-! 不用列出各条 BD 路。由一个没有相反要求的割得到同块的脱锁，也由任一脱锁反向读出这样的割。 -/

namespace Xinghan.Joint.SilentCut

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}
open Xinghan.Joint.Relative
open Xinghan.Joint.Repaint
open Xinghan.Joint.RootAxis (bd rim_colors)
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Two)

def good_cut (G : Graph V) (Y : Seat → V) (g : V → Color) :=
  ∃ A, A (Y .q) ∧ ¬ A (Y .t) ∧ compatible G Y g A

def breakable (G : Graph V) (v : V) (Y : Seat → V) (g : V → Color) :=
  ∃ g₁, same_boundary (cut G v) Y g g₁ ∧ ¬ bd G v Y g₁ (Y .t)

theorem constant (a : Proper (cut G v).edge g) (b : silent (cut G v) g A)
    (q : A (Y .q)) (t : bd G v Y g x) : A x := by
  induction t with
  | start => exact q
  | @step i j h k r ih =>
    have e := k.elim id (fun l => (cut G v).symm l)
    have v₁ := h.ends
    have u := a _ _ e
    have n : first g i ≠ first g j ∧ second g i ≠ second g j := by
      simp only [first,second,Two,tones] at v₁ r ⊢
      grind only
    apply Classical.byContradiction
    intro d
    exact n.2 (b i j ⟨e,n.1,fun f => d (f.mp ih)⟩)

theorem reachable (a : Proper (cut G v).edge g) :
    silent (cut G v) g (bd G v Y g) := by
  rintro x y ⟨e,r,f⟩
  apply Classical.byContradiction
  intro n
  have k : observed g x y = 2 := by unfold first at r; unfold second at n; simp [observed,direction,r,n]
  have j : observed g y x = 2 := (dir_symm _ _).trans k
  exact f ⟨fun h => RootAxis.link_closed (c := tones .B) (d := tones .D)
                    (by simp [tones]) rfl a e k h,
           fun h => RootAxis.link_closed (c := tones .B) (d := tones .D)
                    (by simp [tones]) rfl a ((cut G v).symm e) j h⟩

theorem criterion (m : sheet G v Y fs) (a : Panel G v Y l tones g) :
    good_cut (cut G v) Y g ↔ breakable G v Y g := by
  constructor
  · rintro ⟨A,q,t,c⟩
    obtain ⟨g₁,h,b⟩ := solve m a.proper c
    exact ⟨g₁,h,fun r => t (constant h.1 b q r)⟩
  rintro ⟨g₁,h,d⟩
  have q : g₁ (Y .q) = tones .B := (h.2.2 .q).trans (rim_colors a).2.1
  exact ⟨_,.start (.inl q),d,necessary m a.proper h (reachable h.1)⟩

end Xinghan.Joint.SilentCut
