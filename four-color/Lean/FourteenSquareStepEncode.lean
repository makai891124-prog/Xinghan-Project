import FourteenChangeFieldResult

/-! 把四种颜色放在四个余数上，边增量移去 2 后只剩负一、零、正一。 -/

namespace Xinghan.Joint.SquareStep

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
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}

noncomputable def label (c : Color) := one c.1 + 2 * one c.2

def read (n : Int) : Color := (parity n,decide (2 ≤ n % 4))

def centered (p : V → Int) (x y : V) := (p y - p x) % 4 - 2

def small (k : Int) := -1 ≤ k ∧ k ≤ 1

def double (k : Int) := k = 2 ∨ k = -2

structure narrow (G : Graph V) (fs : List (Face V)) (W : V → V → Int) : Prop where
  bound : ∀ x y, G.edge x y → small (W x y)
  rev : ∀ x y, G.edge x y → W y x = -W x y
  sum : ∀ x y z, CyclicFace fs x y z → double (W x y + W y z + W z x)

theorem same_read : read α = read β ↔ (α-β) % 4 = 0 := by
  simp only [read,Prod.mk.injEq,parity,decide_eq_decide]
  omega

theorem inverse (c : Color) : read (label c) = c := by
  obtain ⟨a,b⟩ := c
  cases a <;> cases b <;> rfl

theorem separated (a : Proper G.edge g) (e : G.edge x y) :
    ((label ∘ g) y - (label ∘ g) x) % 4 ≠ 0 := by
  intro k
  have h := same_read.mpr k
  simp only [Function.comp_apply,inverse] at h
  exact a _ _ e h.symm

theorem exact_sum (a : small (centered p x y)) (b : small (centered p y z))
    (c : small (centered p z x)) :
    double (centered p x y + centered p y z + centered p z x) := by
  unfold double
  unfold small at *
  unfold centered at *
  omega

theorem measure (a : Proper G.edge g) (f : validFaces G fs) :
    narrow G fs (centered (label ∘ g)) := by
  have l : ∀ x y, G.edge x y → small (centered (label ∘ g) x y) := by
    intro x y e
    have t := separated a e
    unfold small centered
    omega
  refine ⟨l,?_,?_⟩
  · intro x y e
    have t := separated a e
    unfold centered
    omega
  intro x y z t
  obtain ⟨i,j,k⟩ := tri_edges f t
  exact exact_sum (l _ _ i) (l _ _ j) (l _ _ k)

end Xinghan.Joint.SquareStep
