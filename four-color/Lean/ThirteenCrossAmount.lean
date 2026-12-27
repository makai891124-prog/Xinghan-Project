import ThirteenCrossCount

/-! 把每条双色边从指定颜色一侧计一次。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
abbrev shade (d : V → Color) (a : Color) := fun i => d i = a

theorem layer_degree (ok : Boundary.Proper G.edge d₁) (ne : b₀ ≠ c₀)
    (s : List V) (i : V) :
    (neighbors (layer G d₁ b₀ c₀).edge s i).length =
      ones s (fun j => G.edge i j ∧ d₁ i = b₀ ∧ d₁ j = c₀) +
      ones s (fun j => G.edge i j ∧ d₁ i = c₀ ∧ d₁ j = b₀) := by
  change ones s (fun j => (layer G d₁ b₀ c₀).edge i j) = _
  apply ones_add
  · intro j
    grind only
  intro j
  have p := ok i j
  simp only [layer,partGraph,Two]
  grind only

theorem layer_double (ok : Boundary.Proper G.edge d₁) (ne : b₀ ≠ c₀) (s : List V) :
    degreeSum (layer G d₁ b₀ c₀).edge s =
    2 * edges G s s (shade d₁ b₀) (shade d₁ c₀) := by
  have h (t : List V) :
      (t.map (fun i => (neighbors (layer G d₁ b₀ c₀).edge s i).length)).sum =
      edges G t s (shade d₁ b₀) (shade d₁ c₀) + edges G t s (shade d₁ c₀) (shade d₁ b₀) := by
    induction t with
    | nil => rfl
    | cons i t ih =>
      rw [List.map_cons,List.sum_cons,layer_degree ok ne,ih,edges_cons,edges_cons G t]
      unfold shade at *
      omega
  have t := h s
  rw [edges_symm G s s (shade d₁ c₀)] at t
  unfold degreeSum
  omega

theorem fits.amount {n : Nat} (e : fits G s d₁ b₀ c₀ n)
    (ok : Boundary.Proper G.edge d₁) (ne : b₀ ≠ c₀) :
    edges G s s (shade d₁ b₀) (shade d₁ c₀) + n =
      ones s (shade d₁ b₀) + ones s (shade d₁ c₀) := by
  have u : ones s (Two d₁ b₀ c₀) = ones s (shade d₁ b₀) + ones s (shade d₁ c₀) :=
    ones_add s (by intro i; unfold shade; grind only) (fun i => Iff.rfl)
  unfold fits at e
  rw [layer_double ok ne] at e
  unfold ones at *
  omega

theorem edges_congr (G : Graph V) (s t : List V) {I J : V → Prop}
    (x : ∀ i, A i ↔ I i) (y : ∀ j, B j ↔ J j) :
    edges G s t A B = edges G s t I J := by
  rw [show A = I from funext fun i => propext (x i),
    show B = J from funext fun j => propext (y j)]

end Xinghan.Joint.Crossing
