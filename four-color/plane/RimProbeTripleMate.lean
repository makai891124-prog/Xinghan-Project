import RimProbeTripleOutside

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

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

def neighbourRow (N : ℕ → Fin 3 → V → Hue) (S : Finset V) (x : V) (n : ℕ)
    (i : Fin 3) (c₀ b₀ : Hue) :=
  ∃ j, footprint S x (N n i) (N n j) ∧ sameInk N x n c₀ i j ∧
    (sameInk N x n q0 i j ∨ sameInk N x n b₀ i j)

variable [Fintype V] (A₃ : ThreeTrack R x p q β N)
include A₃

theorem ThreeTrack.find_mate
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (u : Fin 3)
    (a : f ∈ timed (holes R x) p (afterJoint q) β (loopTick n))
    (b : sameAway x f (N n u)) (e : changedPair (holes R x) S p (afterJoint q) x f i c₀ l)
    (y : l = q0 ∨ l = b₀) : neighbourRow N S x n u c₀ b₀ := by
  have H := h.joint_views z.toCriticalNet k
  obtain ⟨g,r,⟨v,m,u',d⟩,o,t⟩ := H.pair_in (H.closed_beat c _) a e
  have w : resetAt g x q2 ∈ clockRows R x p q β n := mem_clock.mpr
    ⟨h.reset_label z.toCriticalNet k r _,by simp [resetAt]⟩
  obtain ⟨j,E⟩ := A₃.cover n _ w
  have s (i) (a : i ≠ x) : N n j i = g i := by
    rw [E,resetAt,ite_eq_right a]
  have p (c) (d : fixedHue x f g c) : sameInk N x n c u j := by
    intro i a
    rw [s i a,← b i a]
    exact d i a
  refine ⟨j,⟨v,m,u',?_⟩,p _ o,?_⟩
  · rw [s _ u',← b _ u']
    exact d
  rcases y with rfl|rfl
  · exact .inl (p _ t)
  exact .inr (p _ t)
end Frontier

end Xinghan.Plane
