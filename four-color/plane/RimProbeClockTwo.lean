import RimProbeClockShift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable [Fintype V] {B : ℕ → V → Hue}

def sameAway (x : V) (f g : V → Hue) : Prop := ∀ v, v ≠ x → f v = g v

omit [Fintype V] in
theorem FiveViews.beat_mass (h : FiveViews E p y T) (t : Time) (β : Fin 5 → Bool) :
    viewMass T p y (beatAt β t) = viewMass T p y β := by
  unfold beatAt
  split
  · rfl
  exact h.mass_symm _

theorem FullFan.two_rows (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (t : Time)
    (d : viewMass (holes R x) p (afterJoint q) β = 8) :
    ((timed (holes R x) p (afterJoint q) β t).filter fun f => f x = q0).card = 2 := by
  let O := timed (holes R x) p (afterJoint q) β t
  have m := h.joint_views z k
  have n : (O.card:ℤ) = 8 := (m.mass _ _).trans ((m.beat_mass _ _).trans d)
  have u := free_slot_four (show ∀ f ∈ O, ∀ c : Hue, resetAt f x c ∈ O from
    fun _ a c => h.reset_label z k a c)
  change (O.filter fun f => f x = q0).card = 2
  have e : O.card = 8 := by exact_mod_cast n
  rw [u] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) e

omit [Fintype V] in
lemma two_cover {F : Finset (V → Hue)} {u : V → Hue} (a : F.card = 2)
    (m : f ∈ F) (b : g ∈ F) (c : u ∈ F) (n : f ≠ g) : u = f ∨ u = g := by
  have l : ({f,g} : Finset (V → Hue)) ⊆ F := by
    intro x s
    rw [Finset.mem_insert,Finset.mem_singleton] at s
    rcases s with rfl|rfl <;> assumption
  have y : ({f,g} : Finset (V → Hue)) = F :=
    Finset.eq_of_subset_of_card_le l (by simp [n,a])
  simpa only [← y,Finset.mem_insert,Finset.mem_singleton] using c
end Frontier

end Xinghan.Plane
