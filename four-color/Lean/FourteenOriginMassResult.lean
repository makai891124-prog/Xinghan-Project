import FourteenOriginMassMixed

/-! 同一个点上的四次观测可以取任一方向。不同点可独立换向，且可以只测总量。 -/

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

def ones (_ : Point) : Int := 1

theorem nonnegative (p : Point) (L : List Point) : 0 ≤ weight ones p L := by
  induction L with
  | nil => exact Int.le_refl _
  | cons q L ih =>
    simp only [weight,ones]
    split <;> omega

theorem present (p : Point) (L : List Point) : 0 < weight ones p L ↔ p ∈ L := by
  induction L with
  | nil => simp [weight]
  | cons q L ih =>
    have k := nonnegative p L
    simp only [weight,ones,List.mem_cons]
    by_cases h : q = p
    · rw [ite_eq_left h]
      exact ⟨fun _ => .inl h.symm, fun _ => by omega⟩
    rw [ite_eq_right h,Int.zero_add,ih]
    simp [Ne.symm h]

theorem rotate {c : Point} (h : b ≠ (0,0)) (e : c ≠ (0,0)) (w : Point → Int)
    (p : Point) (L : List Point) (α β : Color) :
    answer α b p w L = answer β c p w L := by
  rw [isolate h,isolate e]

theorem read (h : b ≠ (0,0)) (α : Color) (p : Point) (L : List Point) :
    0 < answer α b p ones L ↔ p ∈ L := by
  rw [isolate h,present]

theorem recover {ds : Point → Point} {labels : Point → Color}
    (h : ∀ p, ds p ≠ (0,0))
    (e : ∀ p, answer (labels p) (ds p) p ones L = answer (labels p) (ds p) p ones D) :
    ∀ p, p ∈ L ↔ p ∈ D := by
  intro p
  rw [← read (h p) (labels p) p L,← read (h p) (labels p) p D,e p]

theorem same_mass (h : b ≠ (0,0))
    (e : ∀ x y, mass α b x y ones L = mass α b x y ones D) :
    ∀ p, p ∈ L ↔ p ∈ D := by
  apply recover (labels := fun _ => α) (ds := fun _ => b) (fun _ => h)
  intro p
  simp only [answer,mixed,e]

theorem sample : answer (true,false) (3,-2) (0,0) ones
    [(1,0),(0,1),(-1,0),(0,-1),(0,0)] = 1 := by rfl

end Xinghan.Joint.OriginMass
