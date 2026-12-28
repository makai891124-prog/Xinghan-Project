import FourteenCreaseLabel

/-! 撤去整体镜像与色名，面上的正负关系完整保留整个支撑内的同色关系。 -/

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

def relation (g g' : V → Color) (q : Prop) (x y z : V) :=
  label g x y z = label g' x y z ↔ q

theorem compare_signs (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g')
    (f : side fs x y z) (t : side fs x y w) :
    (g z = g w ↔ g' z = g' w) ↔
      (label g x y z = label g' x y z ↔ label g x y w = label g' x y w) := by
  rw [← fold_read m a f t,← fold_read m b f t]
  have i := (labels m a f).1
  have j := (labels m a t).1
  have k := (labels m b f).1
  have l := (labels m b t).1
  omega

theorem carry (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g')
    (f : same_folds fs g g') (q : Prop) : spreads fs (relation g g' q) := by
  constructor
  · intro i j k t d
    unfold relation at *
    rwa [(labels m a t).2.2.1,(labels m b t).2.2.1,Int.neg_inj] at d
  · intro i j k t d
    unfold relation at *
    rwa [(labels m a t).2.1,(labels m b t).2.1] at d
  intro i j k u t v e
  exact ((compare_signs m a b t v).mp (f _ _ _ _ t v)).symm.trans e

def same_signs (fs : List (Face V)) (g g' : V → Color) :=
  ∃ q : Prop, ∀ x y z, CyclicFace fs x y z → relation g g' q x y z

theorem sign_iff (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g') :
    same_signs fs g g' ↔ same_folds fs g g' := by
  constructor
  · rintro ⟨q,h⟩
    have d (x y z : V) (u : side fs x y z) : relation g g' q x y z := by
      unfold relation
      rw [(labels m a u).2.2.1,(labels m b u).2.2.1,Int.neg_inj]
      rcases u with u|u
      · have t := h _ _ _ u
        unfold relation at t
        rw [(labels m a (.inl u)).2.2.1,(labels m b (.inl u)).2.2.1,Int.neg_inj] at t
        exact t
      exact h _ _ _ u
    intro x y z w f t
    exact (compare_signs m a b f t).mpr ((d _ _ _ f).trans (d _ _ _ t).symm)
  intro h
  obtain ⟨x,y,z,t⟩ := some_face m
  let q := label g x y z = label g' x y z
  have r : side fs x y z := .inl t
  refine ⟨q,?_⟩
  intro i j k f
  exact all_faces m (carry m a b h q) r Iff.rfl (.inl f)

theorem exact_reading (m : Completion.scene G s v Y fs)
    (a : Proper (cut G v).edge g) (b : Proper (cut G v).edge g') :
    same_signs fs g g' ↔ ∃ π : Renaming Color, ∀ x, x ∈ s.erase v → π.f (g x) = g' x := by
  rw [sign_iff m a b,fold_iff m a b,Boundary.align_iff]

end Xinghan.Joint.Crease
