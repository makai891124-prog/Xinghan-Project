import ThirteenCrossPanel

/-! 四种颜色对分别达到接根下界。每层都不留额外边。 -/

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
def fits (G : Graph V) (s : List V) (d : V → Color) (a b : Color) (n : Nat) :=
  degreeSum (layer G d a b).edge s + 2 * n = 2 * (piece s (Two d a b)).length

structure equal_layers (G : Graph V) (s : List V) (f : Ink → Color) (d : V → Color) : Prop where
  ab : fits G s d (f .A) (f .B) 1
  dc : fits G s d (f .D) (f .C) 1
  ac : fits G s d (f .A) (f .C) 2
  bd : fits G s d (f .B) (f .D) 1

theorem layer_equalities (wheel : Wheel G v Y) (sup : Supports (cut G v) s)
    (ok : Good G v d₁) (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1)
    (a : anchors (cut G v) s Y f d₁)
    (eq : mass (cut G v) (mask d₁) s + 10 = 4 * s.length) :
    equal_layers (cut G v) s f d₁ := by
  have k := has_palette ch pair
  have member (i : Seat) := (sup.2 _ _ (wheel.edge i)).1
  have p₀ : d₁ (Y p) = f .A := ch.read p
  have q₀ : d₁ (Y q) = f .B := ch.read q
  have s₀ : d₁ (Y .s) = f .C := ch.read .s
  have ps : Y p ≠ Y .s := fun h => k.ac (p₀.symm.trans ((congrArg d₁ h).trans s₀))
  have ab := rooted_lower sup a.ab (by simp) (by simp [mem_piece,member,Two,q₀])
  have dc := rooted_lower sup a.dc (by simp) (by simp [mem_piece,member,Two,s₀])
  have bd := rooted_lower sup a.bd (by simp) (by simp [mem_piece,member,Two,q₀])
  have ac := rooted_lower sup a.ac (by simp [ps]) (by simp [mem_piece,member,Two,p₀,s₀])
  obtain ⟨m,n⟩ := k.double_count d₁ s
  rw [k.partition ok] at eq
  simp only [layer,List.length_cons,List.length_nil] at *
  constructor <;> unfold fits layer <;> omega

theorem flip_fits (t : fits G s d₁ b₀ c₀ 1) : fits G s d₁ c₀ b₀ 1 := by
  have h : Two d₁ c₀ b₀ = Two d₁ b₀ c₀ := by
    funext v
    exact propext or_comm
  unfold fits layer at *
  rwa [h]

end Xinghan.Joint.Crossing
