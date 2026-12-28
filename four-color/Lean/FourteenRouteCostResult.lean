import FourteenRouteCostTrip

/-! 从指定起点到各点的最短费用在阈值处截断，直接给出全部顶点共用的一份整数高度。 -/

namespace Xinghan.Joint.RouteCost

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
open Xinghan.Joint.SquareStep (small double narrow centered)
open Xinghan.Joint.Heights (sameFaces move)
variable {R : V → V → Prop} {H₁ H₂ : V → Int} {q : V → Int}

def floorAt (R : V → V → Prop) (C : V → V → Int) (Y : Seat → V) (x : V)
    (k : Int) (z : V) (n : Int) :=
  (n = k ∨ trip R C Y x z n) ∧ ∀ b, b = k ∨ trip R C Y x z b → n ≤ b

theorem floor_exists (h : ∀ i j, R i j → 0 ≤ W i j) (a : 0 ≤ k) (Y : Seat → V) (x : V) :
    ∃ p : V → Int, ∀ z, floorAt R W Y x k z (p z) := by
  apply Classical.axiomOfChoice
  intro z
  apply least (fun n => n = k ∨ trip R W Y x z n) _ (.inl rfl)
  rintro n (rfl|t)
  · exact a
  exact nonneg h t

theorem rim_eq (f : ∀ z, floorAt R W Y x k z (p z)) (i j : Seat) :
    p (Y i) ≤ p (Y j) := by
  apply (f _).2
  rcases (f (Y j)).1 with e|v
  · exact .inl e
  exact .inr (.rim v i)

theorem bounds (h : ∀ i j, R i j → 0 ≤ W i j) (a : 0 ≤ k)
    (f : ∀ z, floorAt R W Y x k z (p z)) (z : V) : 0 ≤ p z ∧ p z ≤ k := by
  refine ⟨?_,(f _).2 _ (.inl rfl)⟩
  rcases (f z).1 with b|t
  · omega
  exact nonneg h t

theorem realize (h : ∀ i j, R i j → 0 ≤ W i j) (a : 0 ≤ k) (t : atLeast R W Y x y k) :
    ∃ p, accepts R W Y p ∧ p x = 0 ∧ p y = k ∧ ∀ z, 0 ≤ p z ∧ p z ≤ k := by
  obtain ⟨p,f⟩ := floor_exists h a Y x
  have l := bounds h a f
  refine ⟨p,⟨?_,fun i j => Int.le_antisymm (rim_eq f i j) (rim_eq f j i)⟩,?_,?_,l⟩
  · intro i j e
    rcases (f i).1 with u|u
    · have w := h _ _ e
      have r := l j
      omega
    have n := (f j).2 _ (.inr (.step u e))
    omega
  · exact Int.le_antisymm ((f x).2 _ (.inr .start)) (l x).1
  apply Int.le_antisymm (l y).2
  exact (f y).1.elim (fun e => Int.le_of_eq e.symm) (t _)

theorem exact (h : ∀ i j, R i j → 0 ≤ W i j) (a : 0 ≤ k) :
    atLeast R W Y x y k ↔ ∃ p, accepts R W Y p ∧ p y - p x = k := by
  constructor
  · intro t
    obtain ⟨p,b,u,v,_⟩ := realize h a t
    exact ⟨p,b,by omega⟩
  rintro ⟨p,b,u⟩ n t
  rw [← u]
  exact test b t

end Xinghan.Joint.RouteCost
