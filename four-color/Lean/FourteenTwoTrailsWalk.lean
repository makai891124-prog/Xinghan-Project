import FourteenCommonEdgeBoundary

/-! 每次沿一个剩余的有向边位走出，并把这个位置从表里扣掉。经过同一个顶点不消耗额外资源。 -/

namespace Xinghan.Joint.TwoTrails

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
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge
open Xinghan.Joint.StripFlow (markOut rises)

inductive trail : V → List (Edge V) → V → Prop where
  | zero (x : V) : trail x [] x
  | go {x y z : V} {E : List (Edge V)} : trail y E z → trail x ((x,y)::E) z

theorem start (t : total D (delta (markOut (· = x))) < 0) :
    ∃ y E, D.Perm ((x,y)::E) := by
  obtain ⟨i,j,k,h⟩ := Area.negative t
  have r : i = x := (rises (L := (· = x)) (x := i) (y := j) (by unfold delta at h; omega)).1
  subst i
  exact ⟨j,_,List.perm_cons_erase k⟩

theorem tail_sum (p : V → Int) (k : D.Perm ((x,y)::E)) :
    total E (delta p) = total D (delta p) - (p x - p y) := by
  rw [Surgery.perm_total k,total_cons]
  unfold delta
  omega

def oneUnit (D : List (Edge V)) (x z : V) :=
  ∀ p : V → Int, total D (delta p) = p x - p z

def two (D : List (Edge V)) (x y z w : V) :=
  ∀ p : V → Int, total D (delta p) = p x + p y - p z - p w

theorem walk (t : oneUnit D x z) :
    ∃ E R, D.Perm (E ++ R) ∧ trail x E z := by
  suffices h : ∀ n : Nat, D.length = n → ∃ E R, D.Perm (E ++ R) ∧ trail x E z from h _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing D x with
  | ind n ih =>
    intro m
    by_cases h : z = x
    · subst z
      exact ⟨[],D,List.Perm.refl _,.zero x⟩
    have r : total D (delta (markOut (· = x))) < 0 := by
      rw [t]
      simp [markOut,h]
    obtain ⟨y,S,k⟩ := start r
    have l : S.length < n := by
      have e := k.length_eq
      simp only [List.length_cons] at e
      omega
    have u : oneUnit S y z := by
      intro p
      rw [tail_sum p k,t]
      omega
    obtain ⟨E,R,f,g⟩ := ih _ l u rfl
    exact ⟨(x,y)::E,R,k.trans (f.cons _),.go g⟩

end Xinghan.Joint.TwoTrails
