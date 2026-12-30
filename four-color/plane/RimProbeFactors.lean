import RimProbeFreeze

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

def entry (p : Prop) : ℤ := if p then 1 else 0

def scoreAt (p : Hue → Prop) (x : Hue) : ℤ := entry (p x) - entry (p q2) + entry (p q3)

lemma entry_prod (p q : Prop) [Decidable (p ∧ q)] :
    (if p ∧ q then (1:ℤ) else 0) = entry p * entry q := by
  unfold entry
  by_cases h : p <;> by_cases g : q <;> simp [h,g]

lemma signed_products {J : Type} (F : Finset J) (P Q : J → Hue → Prop) :
    alternateSum (fun x y => ∑ f ∈ F, entry (P f x) * entry (Q f y)) =
    ∑ f ∈ F, scoreAt (P f) q0 * scoreAt (Q f) q1 := by
  unfold alternateSum
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  unfold scoreAt
  ring

def pinnedTo (P : Hue → Prop) (x : Hue) := P q2 ∧ ¬P x ∧ ¬P q3

lemma pinned_iff (P : Hue → Prop) (x : Hue) :
    scoreAt P x < 0 ↔ pinnedTo P x := by
  unfold scoreAt pinnedTo entry
  by_cases m : P q2 <;> by_cases n : P x <;> by_cases v : P q3 <;>
    simp [m,n,v]

lemma positive_lane {P : Hue → Prop} {x : Hue} (t : 0 < scoreAt P x) :
    P x ∨ P q3 := by
  by_contra a
  obtain ⟨p,q⟩ := not_or.mp a
  unfold scoreAt entry at t
  by_cases b : P q2 <;> simp [b,p,q] at t

variable [Fintype V]

def bias (R : V → V → Prop) (u : Fin 6 → V) (f : V → Hue) :=
  scoreAt (allows R (u 2) f) q0 * scoreAt (allows R (u 5) f) q1

theorem factor_window (h : Apart R (u 2) (u 5)) (d : Injective u) :
    alternateSum (windowCounts u (validRows (allEdges R))) = ∑ f ∈ rest R u, bias R u f := by
  have a : windowCounts u (validRows (allEdges R)) =
      fun x y => ∑ f ∈ rest R u, entry (allows R (u 2) f x) * entry (allows R (u 5) f y) := by
    funext x y
    rw [count_shades h d x y]
    exact Finset.sum_congr rfl (fun _ _ => entry_prod _ _)
  rw [a]
  exact signed_products (rest R u) (allows R (u 2)) (allows R (u 5))

end Frontier

end Xinghan.Plane
