import FourteenOriginWalkTrace

/-! 把选择放在同一个连通簇上。闭合条件保证选路不同仍得到同一读数。 -/

namespace Xinghan.Joint.OriginWalk

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

open OriginAtlas (Space joined aligned coherent cluster)

variable {P : Positions G}

def base : Color := (false,false)

def sources (P : Positions G) (y x : V) := ∃ b, Trace P x base y b

theorem source_self (P : Positions G) (y : V) : sources P y y :=
  ⟨_,.stay _ _⟩

theorem next (e : G.edge y z) (h : sources P y x) : sources P z x := by
  obtain ⟨_,j⟩ := h
  exact ⟨_,j.step e⟩

theorem identical (P : Positions G) (h : G.edge y z) : sources P y = sources P z :=
  funext fun _ => propext ⟨next h,next (G.symm h)⟩

noncomputable def start (P : Positions G) (y : V) :=
  Classical.choose (show ∃ x, sources P y x from ⟨y,source_self _ _⟩)

theorem reaches (P : Positions G) (y : V) : sources P y (start P y) :=
  Classical.choose_spec (show ∃ x, sources P y x from ⟨y,source_self _ _⟩)

theorem same_start (P : Positions G) (h : G.edge x y) : start P x = start P y := by
  have e := identical P h
  unfold start
  exact (fun (F H : V → Prop) (e : F = H) (j : ∃ x, F x) (k : ∃ x, H x) =>
    show Classical.choose j = Classical.choose k by cases e; rfl)
      _ _ e ⟨_,source_self P x⟩ ⟨_,source_self P y⟩

noncomputable def color (P : Positions G) (y : V) := Classical.choose (reaches P y)

theorem reads (P : Positions G) (y : V) : Trace P (start P y) base y (color P y) :=
  Classical.choose_spec (reaches P y)

def carries (P : Positions G) (f : V → Color) :=
  ∀ x y (e : G.edge x y), mate (P x y e) (f x) = f y

theorem consistent (a : returns P) : carries P (color P) := by
  intro x y e
  have k := (reads P x).step e
  rw [same_start P e] at k
  exact unique a _ _ _ _ _ k (reads P y)

theorem proper (k : carries P f) : Proper G.edge f := by
  intro x y e
  rw [← k _ _ e]
  exact MovingOrigin.different _ _

theorem restore (a : returns P) : Proper G.edge (color P) :=
  proper (consistent a)

end Xinghan.Joint.OriginWalk
