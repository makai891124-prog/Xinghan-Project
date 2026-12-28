import FourteenTwoTrailsWalk

/-! 两个源向两个终点各送一个单位。第一条迹停下时，另一单位的边界仍然完整。 -/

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

def pairing (x y z w : V) (E T : List (Edge V)) :=
  (trail x E z ∧ trail y T w) ∨ (trail x E w ∧ trail y T z)

def pieces (D : List (Edge V)) (x y z w : V) :=
  ∃ E T R, D.Perm (E ++ (T ++ R)) ∧ pairing x y z w E T

theorem split (t : two D x y z w) : pieces D x y z w := by
  suffices h : ∀ n : Nat, D.length = n → pieces D x y z w from h _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing D x with
  | ind n ih =>
    intro m
    by_cases h : z = x
    · subst z
      have l : oneUnit D y w := fun p => by rw [t]; omega
      obtain ⟨T,R,k,i⟩ := walk l
      exact ⟨[],T,R,k,.inl ⟨.zero _,i⟩⟩
    by_cases j : w = x
    · subst w
      have l : oneUnit D y z := fun p => by rw [t]; omega
      obtain ⟨T,R,k,i⟩ := walk l
      exact ⟨[],T,R,k,.inr ⟨.zero _,i⟩⟩
    have r : total D (delta (markOut (· = x))) < 0 := by
      rw [t]
      simp [markOut,h,j]
      split <;> omega
    obtain ⟨u,S,k⟩ := start r
    have l : S.length < n := by
      have e := k.length_eq
      simp only [List.length_cons] at e
      omega
    have a : two S u y z w := by
      intro p
      rw [tail_sum p k,t]
      omega
    obtain ⟨E,T,R,f,g⟩ := ih _ l a rfl
    refine ⟨(x,u)::E,T,R,k.trans (f.cons _),?_⟩
    rcases g with ⟨v,b⟩|⟨v,b⟩
    · exact .inl ⟨.go v,b⟩
    exact .inr ⟨.go v,b⟩

theorem units (h : trail x E z) (p : V → Int) : total E (delta p) = p x - p z := by
  induction h with
  | zero => change 0 = _; omega
  | go _ ih =>
    rw [total_cons,ih]
    unfold delta
    omega

end Xinghan.Joint.TwoTrails
