import FourteenPortReachResult

/-! 带费用的有向通路。允许用零费用把所有指定圈点连成一体。只对总费用作归纳，不要求简单路。 -/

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

inductive trip (R : V → V → Prop) (C : V → V → Int) (Y : Seat → V) (x : V) :
    V → Int → Prop where
  | start : trip R C Y x x 0
  | step {i j : V} {n : Int} (p : trip R C Y x i n) (e : R i j) :
      trip R C Y x j (n + C i j)
  | rim {n : Int} {i : Seat} (p : trip R C Y x (Y i) n) (j : Seat) :
      trip R C Y x (Y j) n

def accepts (R : V → V → Prop) (C : V → V → Int) (Y : Seat → V) (p : V → Int) :=
  (∀ i j, R i j → p j - p i ≤ C i j) ∧ ∀ i j, p (Y i) = p (Y j)

def atLeast (R : V → V → Prop) (C : V → V → Int) (Y : Seat → V) (x y : V) (k : Int) :=
  ∀ n, trip R C Y x y n → k ≤ n

theorem test (h : accepts R W Y p) (t : trip R W Y x y k) : p y - p x ≤ k := by
  induction t with
  | start => omega
  | step _ e ih =>
    have r := h.1 _ _ e
    omega
  | @rim n i _ j ih =>
    rw [h.2 _ i]
    exact ih

theorem nonneg (h : ∀ i j, R i j → 0 ≤ W i j) (t : trip R W Y x y k) : 0 ≤ k :=
  by simpa using (test (p := fun _ => 0) (R := R) (W := W)
    ⟨fun i j e => by simpa using h i j e,fun _ _ => rfl⟩ t)

theorem least (B : Int → Prop) (h : ∀ k, B k → 0 ≤ k) (i : B k) :
    ∃ n, B n ∧ ∀ l, B l → n ≤ l := by
  suffices u : ∀ m : Nat, k.toNat = m → ∃ n, B n ∧ ∀ l, B l → n ≤ l from u _ rfl
  intro m
  induction m using Nat.strongRecOn generalizing k with
  | ind m ih =>
    intro e
    by_cases b : ∀ l, B l → k ≤ l
    · exact ⟨k,i,b⟩
    simp only [Classical.not_forall] at b
    obtain ⟨l,t,f⟩ := b
    have q := h l t
    exact ih l.toNat (by omega) t rfl

end Xinghan.Joint.RouteCost
