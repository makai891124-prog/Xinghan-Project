import FourteenOddFlowResult

/-! 输送奇偶只用一份边表。对任意点集给出边界条件，计算时不需要先找各簇。 -/

namespace Xinghan.Joint.ChangeField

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
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)
open Xinghan.Joint.ClusterParity
open Xinghan.Joint.OneSeat (binaryGoal single)
variable {ν η : V → Bool}
open Xinghan.Joint.OddFlow

def routes (fs : List (Face V)) (Y : Seat → V) (D : List (Edge V)) (W : V → V → Int) :=
  ∀ h : V → Bool, (∀ i, h (Y i) = false) → countAt fs h % 2 = total D (payment W h) % 2

def stays (D : List (Edge V)) (μ : V → Bool) (W : V → V → Int) :=
  ∀ x y, (x,y) ∈ D → W x y ≠ 0 → μ x = μ y

theorem realize (m : sheet G v Y fs) (u : insideList Y fs D)
    (a : Proper (cut G v).edge g) :
    routes fs Y D (current fs g) ∧ stays D (first g) (current fs g) := by
  refine ⟨fun _ r => response m a u r,?_⟩
  intro x y i n
  obtain ⟨⟨z,t⟩,⟨w,f⟩⟩ := sidesOf u i
  exact ((live m a t f).mp n).1

noncomputable def loss (W : V → V → Int) (ν : V → Bool) (x y : V) : Int :=
  if ν x = ν y then 0 else W x y

theorem loss_only (m : sheet G v Y fs) (u : insideList Y fs D)
    (t : unionOf (cut G v) Y ν h) (W : V → V → Int) :
    total D (payment W h) = total D (payment (loss W ν) h) := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ i
  have j := t.1 x y (edgeOf m u i)
  by_cases k : ν x = ν y
  · simp [payment,j k]
  simp [payment,loss,k]

def recovers (G : Graph V) (Y : Seat → V) (D : List (Edge V)) (W : V → V → Int)
    (ν : V → Bool) :=
  ∀ h, unionOf G Y ν h → total D (payment (loss W ν) h) % 2 = 0

theorem criterion (m : sheet G v Y fs) (u : insideList Y fs D) (a : routes fs Y D W) :
    extendsFirst (cut G v) ν ↔ thin fs ν ∧ recovers (cut G v) Y D W ν := by
  rw [FaceParity.criterion m]
  apply and_congr_right
  intro _
  exact forall_congr' fun h => forall_congr' fun t => by
    rw [a h t.2,loss_only m u t]

theorem stays_ok (m : sheet G v Y fs) (u : insideList Y fs D) (a : routes fs Y D W)
    (r : stays D ν W) (t : thin fs ν) : extendsFirst (cut G v) ν := by
  apply (criterion m u a).mpr
  refine ⟨t,fun h _ => ?_⟩
  have e : total D (payment (loss W ν) h) = 0 := by
    have k : D.map (fun d => payment (loss W ν) h d.1 d.2) = D.map (fun _ => (0:Int)) := by
      apply List.map_congr_left
      rintro ⟨x,y⟩ i
      have l : loss W ν x y = 0 := by
        unfold loss
        have j := r _ _ i
        grind only
      simp [payment,l]
    unfold total
    rw [k]
    generalize D = E
    induction E with
    | nil => rfl
    | cons x E ih => exact (Int.zero_add _).trans ih
  rw [e]
  rfl

theorem extension (m : sheet G v Y fs) (u : insideList Y fs D) :
    extendsFirst (cut G v) μ ↔ thin fs μ ∧ ∃ W, routes fs Y D W ∧ stays D μ W := by
  constructor
  · rintro ⟨g,a,rfl⟩
    exact ⟨not_flat a m.shortest.1.1,_,realize m u a⟩
  rintro ⟨t,W,h,k⟩
  exact stays_ok m u h k t

end Xinghan.Joint.ChangeField
