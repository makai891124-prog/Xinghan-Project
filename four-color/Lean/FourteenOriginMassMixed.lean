import FourteenGridWindowResult

/-! 只记同一象限中的整数总量。四次跳跃的混合差分，精确读回指定点的权重。 -/

namespace Xinghan.Joint.OriginMass

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (pull along norm scale)
open JointHit (single hits leaves pins separates)
open RotatingField (half sheet)
variable {b p q : Point} {S T : Point → Prop} {m n : Int}

open GridWindow (bound Camera axes reads)
variable {L D : List Point} {w₀ : Point → Int}

def advance (a : Bool) (x : Int) := if a then x+1 else x-1

def camera (α : Color) (b : Point) (x y : Int) : Camera :=
  (b,bound α.1 x,bound α.2 y)

local instance (a : Bool) (t u : Int) : Decidable (half a t u) := by
  unfold half
  cases a
  · exact inferInstanceAs (Decidable (u ≤ t))
  exact inferInstanceAs (Decidable (t ≤ u))

local instance (a : Color) (c : Camera) (p : Point) : Decidable (reads a c p) := by
  unfold reads sheet
  infer_instance

def mass (α : Color) (b : Point) (x y : Int) (w : Point → Int) : List Point → Int
  | [] => 0
  | p::L => (if reads α (camera α b x y) p then w p else 0) + mass α b x y w L

def mixed (α : Color) (x y : Int) (M : Int → Int → Int) :=
  M x y - M (advance α.1 x) y - M x (advance α.2 y) +
    M (advance α.1 x) (advance α.2 y)

def answer (α : Color) (b p : Point) (w : Point → Int) (L : List Point) :=
  mixed α (pull b p).1 (pull b p).2 (fun x y => mass α b x y w L)

def weight (w : Point → Int) (p : Point) : List Point → Int
  | [] => 0
  | q::L => (if q = p then w q else 0) + weight w p L

theorem clear (α : Color) (b : Point) (x y : Int) :
    GridWindow.clear (camera α b x y) := by
  intro q
  simp only [axes,scale,camera,bound]
  split <;> split <;> omega

theorem exactly (α : Color) (b p : Point) (x y : Int) :
    reads α (camera α b x y) p ↔ half α.1 x (pull b p).1 ∧ half α.2 y (pull b p).2 :=
  and_congr (GridWindow.between _ _ _) (GridWindow.between _ _ _)

theorem jump (a : Bool) (x y : Int) :
    half a (advance a x) y ↔ half a x y ∧ y ≠ x := by
  cases a <;> simp [advance,half] <;> omega

theorem same (a : Bool) (x : Int) : half a x x := by
  cases a <;> simp [half]

theorem one_point (α : Color) (x y s t w : Int) :
    mixed α x y (fun a b => if half α.1 a s ∧ half α.2 b t then w else 0) =
      if s = x ∧ t = y then w else 0 := by
  unfold mixed
  simp only [jump]
  by_cases a : s = x
  · subst s
    by_cases h : t = y
    · subst t
      simp [same]
    simp [same,h]
  by_cases h : t = y
  · subst t
    simp [same,a]
  simp [a,h]
  omega

theorem isolate (h : b ≠ (0,0)) (α : Color) (p : Point) (w₀ : Point → Int)
    (L : List Point) : answer α b p w₀ L = weight w₀ p L := by
  induction L with
  | nil => simp [answer,weight,mixed,mass]
  | cons q L ih =>
    have a := one_point α (pull b p).1 (pull b p).2 (pull b q).1 (pull b q).2 (w₀ q)
    have e : (pull b q).1 = (pull b p).1 ∧ (pull b q).2 = (pull b p).2 ↔ q = p :=
      ⟨fun t => GridWindow.faith h _ _ (Prod.ext t.1 t.2),fun t => by rw [t]; exact ⟨rfl,rfl⟩⟩
    simp only [e] at a
    simp only [answer,weight,mixed,mass,exactly] at ih a ⊢
    omega

end Xinghan.Joint.OriginMass
