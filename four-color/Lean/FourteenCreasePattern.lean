import FourteenCreaseDisc

/-! 在每条公共边的两侧，只问两个第三点是否同色。这个布尔值足以传递初始三角面的对齐。 -/

namespace Xinghan.Joint.Crease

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Joint.SignField
open Xinghan.Boundary (Pattern Renaming)
variable {g' : V → Color} {P : V → V → V → Prop}

def same_folds (fs : List (Face V)) (g g' : V → Color) :=
  ∀ x y z w, side fs x y z → side fs x y w → (g z = g w ↔ g' z = g' w)

def pins (π : Renaming Color) (g g' : V → Color) (x y z : V) :=
  π.f (g x) = g' x ∧ π.f (g y) = g' y ∧ π.f (g z) = g' z

theorem transfer (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g')
    (h : same_folds fs g g') (π : Renaming Color) : spreads fs (pins π g g') := by
  refine ⟨fun _ _ _ _ q => ⟨q.2.1,q.1,q.2.2⟩,fun _ _ _ _ q => ⟨q.2.1,q.2.2,q.1⟩,?_⟩
  intro x y z w f t k
  obtain ⟨i,j,r⟩ := k
  refine ⟨i,j,?_⟩
  by_cases u : g z = g w
  · rw [← u,r,(h x y z w f t).mp u]
  have d : Kempe.Distinct g x y z w :=
    ⟨a _ _ (f.edge m),(a _ _ (f.roll.roll.edge m)).symm,
      (a _ _ (t.roll.roll.edge m)).symm,a _ _ (f.roll.edge m),a _ _ (t.roll.edge m),u⟩
  rcases d.covers (π.undo (g' w)) with e|e|e|e
  · have p := congrArg π.f e
    rw [π.rightInv,i] at p
    exact False.elim (b _ _ (t.roll.roll.edge m) p)
  · have p := congrArg π.f e
    rw [π.rightInv,j] at p
    exact False.elim (b _ _ (t.roll.edge m) p.symm)
  · have p := congrArg π.f e
    rw [π.rightInv,r] at p
    exact False.elim (u ((h _ _ _ _ f t).mpr p.symm))
  rw [← e,π.rightInv]

theorem align_triangle (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g')
    (f : side fs x y z) : ∃ π, pins π g g' x y z := by
  let S := fun i => i = x ∨ i = y ∨ i = z
  have p : Pattern S g g' := by
    have i := a _ _ (f.edge m)
    have j := a _ _ (f.roll.edge m)
    have k := a _ _ (f.roll.roll.edge m)
    have u := b _ _ (f.edge m)
    have w := b _ _ (f.roll.edge m)
    have r := b _ _ (f.roll.roll.edge m)
    intro i j m n
    unfold S at m n
    grind only
  obtain ⟨π,d⟩ := Boundary.align_iff.mp p
  exact ⟨π,d _ (.inl rfl),d _ (.inr (.inl rfl)),d _ (.inr (.inr rfl))⟩

theorem fold_iff (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g') :
    same_folds fs g g' ↔ Pattern (fun x => x ∈ s.erase v) g g' := by
  constructor
  · intro h
    obtain ⟨x,y,z,u⟩ := some_face m
    have f : side fs x y z := .inl u
    obtain ⟨π,d⟩ := align_triangle m a b f
    apply Boundary.align_iff.mpr
    refine ⟨π,?_⟩
    intro i n
    obtain ⟨j,k,e⟩ := (m.sites.2 i).mp n
    exact (all_faces m (transfer m a b h π) f d (y := y) (b := j) (c := k) (.inl e)).1
  intro t x y z w e f
  exact t _ _ (corner_mem m e.roll.roll) (corner_mem m f.roll.roll)

end Xinghan.Joint.Crease
