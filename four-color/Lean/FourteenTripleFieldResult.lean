import FourteenTripleFieldLocated

/-! 把三重乘积读回同一个内点的四类面。四类都出现，而且模三净量两正两负。 -/

namespace Xinghan.Joint.TripleField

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
open Xinghan.Joint.Clusters

def orient (u : Bool) (σ : V → V → V → Int) := if u then inverse σ else σ

theorem orient_ok (a : balanced Y fs σ) (u : Bool) : balanced Y fs (orient u σ) := by
  cases u
  · exact a
  exact negate a

theorem four_parts (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (n : internal Y x) (u w : Bool) :
    charge fs (part σ (cell σ (orient u τ) (orient w ρ))) x =
      (if u = w then charge fs (product σ τ ρ) x else (-charge fs (product σ τ ρ) x) % 3) := by
  rw [← mixed_read a (orient_ok b u) (orient_ok c w) n]
  cases u <;> cases w <;> simp only [orient,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
    invert_middle,invert_last,neg_charge] <;> unfold charge <;> omega

theorem hit (h : charge fs (part σ A) x ≠ 0) :
    ∃ y z, CyclicFace fs x y z ∧ A x y z := by
  apply Classical.byContradiction
  intro no
  apply h
  have g : total (linkTable fs x) (part σ A x) = 0 := by
    rw [← total_zero (linkTable fs x)]
    apply total_on
    intro i j t
    have f : ¬A x i j := fun k => no ⟨i,j,mem_table.mp t,k⟩
    simp [part,f]
  rw [charge,g]
  rfl

theorem joint_point (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : located Y fs i₁ σ) (b : located Y fs i₂ τ) (c : located Y fs i₃ ρ)
    (p : i₁ ≠ i₂) (q : i₁ ≠ i₃) (r : i₂ ≠ i₃) :
    ∃ x, internal Y x ∧ charge fs (product σ τ ρ) x ≠ 0 ∧
      ∀ u w, ∃ y z, CyclicFace fs x y z ∧ cell σ (orient u τ) (orient w ρ) x y z := by
  obtain ⟨x,n,t⟩ := any_three m bad a b c p q r
  refine ⟨x,n,t,?_⟩
  intro u w
  apply hit
  rw [four_parts a.1 b.1 c.1 n]
  unfold charge at *
  split <;> omega

end Xinghan.Joint.TripleField
