import ThirteenCrossGrow

/-! 四组颜色对把跨组边各分走一次，把顶点各分走两次。 -/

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
structure palette (f : Ink → Color) : Prop where
  ab : f .A ≠ f .B
  ac : f .A ≠ f .C
  ad : f .A ≠ f .D
  bc : f .B ≠ f .C
  bd : f .B ≠ f .D
  cd : f .C ≠ f .D
  hit : (f .B).1 = (f .C).1
  rest : (f .A).1 = (f .D).1
  apart : (f .A).1 ≠ (f .B).1
  cover : ∀ x : Color, x = f .A ∨ x = f .B ∨ x = f .C ∨ x = f .D

theorem has_palette (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1) : palette f := by
  have g := outside_pair ch pair .A (by decide) (by decide)
  have t := outside_pair ch pair .D (by decide) (by decide)
  have u := (Bool.eq_not_of_ne g).trans (Bool.eq_not_of_ne t).symm
  have e : f .B ≠ f .C := fun eq => nomatch ch.separate eq
  have d : f .A ≠ f .D := fun eq => nomatch ch.separate eq
  refine ⟨(fun h => nomatch ch.separate h),(fun h => nomatch ch.separate h),d,e,
    (fun h => nomatch ch.separate h),(fun h => nomatch ch.separate h),pair,u,g,?_⟩
  intro x
  by_cases h : x.1 = (f .B).1
  · have := Fixed.two_in_one_bit _ _ _ e pair h
    grind only
  have m := (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne g).symm
  have := Fixed.two_in_one_bit _ _ _ d u m
  grind only

def layer (G : Graph V) (d : V → Color) (a b : Color) :=
  partGraph G (Two d a b)

def together (G H : Graph V) : Graph V where
  edge i j := G.edge i j ∨ H.edge i j
  symm h := h.imp G.symm H.symm
  irr i u := u.elim (G.irr i) (H.irr i)

theorem sum_two (s : List V)
    (d : ∀ i j, G.edge i j → ¬ H.edge i j) :
    degreeSum (together G H).edge s = degreeSum G.edge s + degreeSum H.edge s := by
  let L : Graph V := ⟨fun _ _ => False,fun h => h,fun _ => id⟩
  have u := four_graphs (G := G) (J := H) (H := together G H) (L := L)
    (fun i j => ⟨Iff.rfl,⟨False.elim,fun m => d _ _ m.1 m.2⟩⟩) s
  rw [degreeSum_zero L (by rintro ⟨_,_,e⟩; exact e),Nat.add_zero] at u
  exact u.symm

theorem length_two (s : List V) (h₀ : ∀ i, A i ↔ ¬B i) :
    (piece s A).length + (piece s B).length = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    unfold piece at *
    by_cases h : B x <;> simp [h₀ x,h] <;> omega

theorem palette.double_count (k : palette f) (d : V → Color) (s : List V) :
    (piece s (Two d (f .A) (f .B))).length + (piece s (Two d (f .D) (f .C))).length = s.length ∧
    (piece s (Two d (f .A) (f .C))).length + (piece s (Two d (f .B) (f .D))).length = s.length := by
  obtain ⟨a,b,c,e,j,n,_,_,_,p⟩ := k
  constructor <;> apply length_two <;> intro x <;> have := p (d x) <;> unfold Two <;> grind only

theorem palette.partition (k : palette f) (ok : Boundary.Proper G.edge d₁) (s : List V) :
    mass G (mask d₁) s =
    degreeSum (layer G d₁ (f .A) (f .B)).edge s + degreeSum (layer G d₁ (f .D) (f .C)).edge s +
    (degreeSum (layer G d₁ (f .A) (f .C)).edge s + degreeSum (layer G d₁ (f .B) (f .D)).edge s) := by
  obtain ⟨a,b,c,e,j,n,h₁,h₂,h₃,p⟩ := k
  let AB := layer G d₁ (f .A) (f .B)
  let DC := layer G d₁ (f .D) (f .C)
  let AC := layer G d₁ (f .A) (f .C)
  let BD := layer G d₁ (f .B) (f .D)
  have g : ∀ i j, AB.edge i j → ¬ DC.edge i j := by
    simp only [AB,DC,layer,partGraph,Two]
    intro i j
    grind only
  have z : ∀ i j, AC.edge i j → ¬ BD.edge i j := by
    simp only [AC,BD,layer,partGraph,Two]
    intro i j
    grind only
  have t : ∀ i j, (together AB DC).edge i j → ¬(together AC BD).edge i j := by
    intro i j
    have w := ok i j
    simp only [together,AB,DC,AC,BD,layer,partGraph,Two]
    grind only
  rw [←sum_two s g,←sum_two s z,←sum_two s t]
  apply degreeSum_congr (G := band G (mask d₁))
  intro i j _ _
  have w := ok i j
  have y := p (d₁ i)
  have z := p (d₁ j)
  simp only [band,mask,together,AB,DC,AC,BD,layer,partGraph,Two]
  grind only

end Xinghan.Joint.Crossing
