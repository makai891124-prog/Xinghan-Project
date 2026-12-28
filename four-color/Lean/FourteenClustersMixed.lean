import FourteenClustersSwitch

/-! 两簇可共用面。共用部分在每一点净量为零，就不会改变另一簇的读数。 -/

namespace Xinghan.Joint.Clusters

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
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {A B C : V → V → V → Prop}

def together (A B : V → V → V → Prop) := fun x y z => A x y z ∧ B x y z

def separate (fs : List (Face V)) (A B : V → V → V → Prop) :=
  ∀ x y z, CyclicFace fs x y z → A x y z → ¬ B x y z

def silent (fs : List (Face V)) (σ : V → V → V → Int) (A : V → V → V → Prop) :=
  ∀ x, charge fs (part σ A) x = 0

theorem separate.symm (d : separate fs A B) : separate fs B A :=
  fun _ _ _ t b a => d _ _ _ t a b

theorem separate.silent (d : separate fs A B) (σ : V → V → V → Int) :
    silent fs σ (together A B) := by
  intro x
  unfold charge
  have u : total (linkTable fs x) (part σ (together A B) x) = 0 := by
    rw [← total_zero (linkTable fs x)]
    apply total_on
    intro i j m
    have n : ¬together A B x i j := fun a => d _ _ _ (mem_table.mp m) a.1 a.2
    simp [part,n]
  rw [u]
  rfl

theorem mixed (fs : List (Face V)) (σ : V → V → V → Int) (A B : V → V → V → Prop)
    (x : V) : charge fs (part (flip σ A) B) x =
      (charge fs (part σ B) x + charge fs (part σ (together A B)) x) % 3 := by
  have e : part (flip σ A) B = flip (part σ B) A := by
    funext i j k
    unfold part flip
    grind only
  have f : part (part σ B) A = part σ (together A B) := by
    funext i j k
    unfold part together
    grind only
  rw [e,flip_effect,f]

theorem independent (h : silent fs σ (together A B)) (x : V) :
    charge fs (part (flip σ A) B) x = charge fs (part σ B) x := by
  rw [mixed,h x,Int.add_zero]
  unfold charge
  omega

theorem free.after (b : free Y fs σ B) (d : silent fs σ (together A B)) :
    free Y fs (flip σ A) B := by
  refine ⟨b.same,fun x u => (independent d x).trans (b.inside _ u),?_⟩
  obtain ⟨o,h⟩ := b.visible
  exact ⟨o,fun p => h ((independent d (Y o)).symm.trans p)⟩

theorem free.changes (a : free Y fs σ A) : rim Y fs σ ≠ rim Y fs (flip σ A) := by
  intro e
  obtain ⟨i,t⟩ := a.visible
  have x := congrFun e i
  unfold rim at *
  rw [flip_effect] at x
  unfold charge at *
  omega

end Xinghan.Joint.Clusters
