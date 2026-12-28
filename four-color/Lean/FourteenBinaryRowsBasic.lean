import FourteenExchangeDiskResult

/-! 指定第一位，找第二位在各条边上是否改变。每张三角面提出一个模二方程。 -/

namespace Xinghan.Joint.BinaryRows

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

def basic (μ : V → Bool) (W : V → V → Int) :=
  (∀ x y, W x y = W y x) ∧ ∀ x y, μ x = μ y → W x y = 1

def row (W : V → V → Int) (f : Face V) := total (sides f) W

def works (ts : List (Face V)) (W : V → V → Int) := ∀ f ∈ ts, row W f % 2 = 0

def feasible (μ : V → Bool) (ts : List (Face V)) := ∃ W, basic μ W ∧ works ts W

def shut (μ : V → Bool) (D : List (Edge V)) :=
  ∀ x y, (x,y) ∈ D → μ x ≠ μ y → (y,x) ∈ D

def check (μ : V → Bool) (fs : List (Face V)) :=
  ∀ ts : List (Face V), ts ⊆ fs → (ts.flatMap sides).Nodup →
    shut μ (ts.flatMap sides) → ts.length % 2 = 0

theorem row_at (W : V → V → Int) (x y z : V) :
    row W (x,y,z) = W x y + W y z + W z x := by
  unfold row sides
  simp only [total_cons]
  change _ + (_ + (_ + 0)) = _
  omega

theorem flat_of (h : works ts W) : flat ts 2 W := by
  intro x y z t
  rw [Int.dvd_iff_emod_eq_zero]
  rcases t with t|t|t <;> have r := h _ t <;> rw [row_at] at r <;> omega

theorem sum_of (h : works ts W) : total (ts.flatMap sides) W % 2 = 0 := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    have k := ih fun t n => h _ (List.mem_cons_of_mem f n)
    have l := h f List.mem_cons_self
    unfold row at l
    rw [List.flatMap_cons,total_append]
    omega

theorem triple (ts : List (Face V)) : (ts.flatMap sides).length = 3 * ts.length := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    cases f
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp only [sides,List.length_cons,List.length_nil]
    omega

end Xinghan.Joint.BinaryRows
