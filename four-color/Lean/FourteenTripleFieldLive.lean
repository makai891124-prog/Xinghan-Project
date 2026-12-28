import FourteenTripleFieldDelta

/-! 三份读数在边界的归零位置两两有别，任何两条变化的共同部分就必须在某处被看见。 -/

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

def differs (Y : Seat → V) (fs : List (Face V)) (σ τ : V → V → V → Int) :=
  ∃ i, ¬(rim Y fs σ i = 0 ↔ rim Y fs τ i = 0)

theorem differs.symm (d : differs Y fs σ τ) : differs Y fs τ σ := by
  obtain ⟨i,n⟩ := d
  exact ⟨i,fun u => n u.symm⟩

theorem differs.neg (d : differs Y fs σ τ) : differs Y fs σ (inverse τ) := by
  obtain ⟨i,n⟩ := d
  refine ⟨i,?_⟩
  unfold rim at *
  rw [neg_charge]
  unfold charge at *
  omega

theorem change (a : balanced Y fs σ) (b : balanced Y fs τ) (d : differs Y fs σ τ) :
    free Y fs σ (delta σ τ) := by
  refine ⟨delta_consistent a b,?_,?_⟩
  · intro x t
    rw [potential a b,b.close _ t,a.close _ t]
    rfl
  obtain ⟨i,n⟩ := d
  refine ⟨i,?_⟩
  unfold rim at *
  rw [potential a b]
  unfold charge at *
  omega

def cell (σ τ ρ : V → V → V → Int) := Clusters.together (delta σ τ) (delta σ ρ)

theorem cell_ok (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ) :
    consistent fs (cell σ τ ρ) := by
  intro i j k t
  unfold cell Clusters.together
  rw [delta_consistent a b _ _ _ t,delta_consistent a c _ _ _ t]

theorem not_silent (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (ab : differs Y fs σ τ) (ac : differs Y fs σ ρ) (bc : differs Y fs τ ρ) :
    ∃ x, charge fs (part σ (cell σ τ ρ)) x ≠ 0 := by
  apply contact m bad a (change a b ab) (change a c ac)
  intro q
  obtain ⟨i,t⟩ := bc
  have h := q i
  unfold rim at *
  rw [exchanged a b,exchanged a c] at h
  unfold charge at *
  omega

theorem live (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (ab : differs Y fs σ τ) (ac : differs Y fs σ ρ) (bc : differs Y fs τ ρ)
    (n : neutral Y fs σ (cell σ τ ρ)) : free Y fs σ (cell σ τ ρ) := by
  refine ⟨cell_ok a b c,n,?_⟩
  obtain ⟨x,t⟩ := not_silent m bad a b c ab ac bc
  by_cases e : ∃ o, Y o = x
  · obtain ⟨i,rfl⟩ := e
    exact ⟨i,t⟩
  exact False.elim (t (n x fun o f => e ⟨o,f⟩))

end Xinghan.Joint.TripleField
