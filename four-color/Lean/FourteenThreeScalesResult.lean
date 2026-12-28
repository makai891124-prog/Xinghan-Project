import FourteenThreeScalesCapacity

/-! 回到精确等长。整点共用一个分母，在水平面恰是二色，在 x+y+z=0 恰是三色。 -/

namespace Xinghan.Joint.ThreeScales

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}
open Xinghan.Joint.Scales (Names admissible width uses)
variable {N A B H₁ : Point}
open Xinghan.Joint.SectionPlane (prod)
variable {X Z : Pair}

def fixed (G : Graph V) (N : Point) :=
  ∃ (p : V → Point) (d : Int), d ≠ 0 ∧ (∀ x, prod N (p x) = 0) ∧
    ∀ x y, G.edge x y → norm (p x) (p y) = 2*d*d

def corner (i : Fin 3) : Point :=
  if i.val = 0 then (1,0,-1) else if i.val = 1 then (0,1,-1) else origin

theorem lies (i : Fin 3) : prod plane (corner i) = 0 := by
  unfold corner
  split
  · rfl
  split <;> rfl

theorem side {i j : Fin 3} (h : i ≠ j) : norm (corner i) (corner j) = 2 := by
  have k : i.val ≠ j.val := fun t => h (Fin.ext t)
  have a := i.isLt
  have b := j.isLt
  simp only [corner,origin,norm,Lattice.sq]
  grind only

theorem tilted (G : Graph V) : fixed G plane ↔ uses G 3 := by
  constructor
  · rintro ⟨p,d,r,t,h⟩
    obtain ⟨n,i⟩ := shared r
    obtain ⟨D,k,j⟩ := one n
    have v : fits G D :=
      ⟨p,t,fun x y e => ⟨n,j,by rw [h _ _ e]; exact i⟩⟩
    have w := (exact G D).mp v
    rwa [k,Nat.pow_one] at w
  rintro ⟨f,u⟩
  exact ⟨corner ∘ f,1,by omega,fun _ => lies _,fun _ _ e => side (u _ _ e)⟩

def endPoint (i : Fin 2) : Point := (i.val,i.val,0)

theorem horizontal (G : Graph V) : fixed G (0,0,1) ↔ uses G 2 := by
  constructor
  · rintro ⟨p,d,r,t,h⟩
    obtain ⟨n,i⟩ := Lattice.shared r
    obtain ⟨D,k,j⟩ := one n
    have v : SectionPlane.fits G (0,0,1) D :=
      ⟨p,t,fun x y e => ⟨n,j,by rw [h _ _ e]; exact i⟩⟩
    have w := (SectionPlane.horizontal G D).mp v
    rwa [k,Nat.pow_one] at w
  rintro ⟨f,u⟩
  refine ⟨endPoint ∘ f,1,by omega,fun _ => by simp [SectionPlane.prod,endPoint],?_⟩
  intro x y e
  have k : (f x).val ≠ (f y).val := fun b => u _ _ e (Fin.ext b)
  have j : ((f x).val:Int)-(f y).val = 1 ∨ ((f x).val:Int)-(f y).val = -1 := by omega
  simp only [Function.comp_apply,norm,endPoint,Lattice.sq]
  rcases j with j|j <;> rw [j] <;> rfl

end Xinghan.Joint.ThreeScales
