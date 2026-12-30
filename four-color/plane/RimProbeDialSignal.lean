import RimProbeDialWrap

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

def tickAt (t : Time) : Fin 5 := ⟨(2*t.val)%5,Nat.mod_lt _ (by decide)⟩

def pulse (f g : V → Hue) (x : V) := ∀ v, v ≠ x →
  (f v = q2 ↔ g v = q1) ∧ (f v = q3 ↔ g v = q2)

def tickSet (A : Time → V → Hue) (v : V) (t : Time) : Prop := A t v = q2

lemma tick_lookup (i : Fin 5) (t : Time) :
    lockB (i - tickAt t) = q2 ↔ outer (tickSeat i) t := by
  revert t
  match i with
  | 0 | 1 | 2 | 3 | 4 => unfold tickSeat; simp only [five_vals,Ten.outer];decide

lemma ticks_are_spaced (c : ∀ t, pulse (A t) (A (t+1)) x) (u : v ≠ x) :
    Sparse (tickSet A v) := by
  intro t a
  have e := (c t v u).1.mp a
  refine ⟨fun d => (by decide : q1 ≠ q2) (e.symm.trans d),fun d => ?_⟩
  unfold tickSet at d
  rw [← two_ticks] at d
  exact (by decide : q1 ≠ q3) (e.symm.trans ((c (t+1) v u).2.mpr d))

lemma tick_missing (c : ∀ t, pulse (A t) (A (t+1)) x) (u : v ≠ x) (t : Time)
    (d : ¬recent (tickSet A v) t) : A (t+1) v = q0 := by
  have a : A (t+1) v ≠ q1 := fun w => d (.inl ((c t v u).1.mpr w))
  have b : A (t+1) v ≠ q2 := fun w => d (.inr (.inl w))
  have e : A (t+1) v ≠ q3 := fun w => d (.inr (.inr (by
    unfold tickSet
    rw [← two_ticks]
    exact (c (t+1) v u).2.mp w)))
  exact (by decide : ∀ y : Hue, y ≠ q1 → y ≠ q2 → y ≠ q3 → y = q0) _ a b e

end Frontier

end Xinghan.Plane
