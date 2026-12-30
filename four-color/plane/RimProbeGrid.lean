import RimProbePin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
open Spin
variable {V I : Type} [LinearOrder I] {i j k l : I}
variable {u : I → V} {E : Finset (V × V)} {T : Tables V}
variable {p : V → Bool} {w : I → Bool} {f : V → Hue}


def weightAt (u : I → V) (T : Tables V) (y : I → Hue) : ℤ :=
  ((T.filter (fun f => f ∘ u = y)).card : ℤ)

omit [LinearOrder I] in
lemma weight_sum (u : I → V) (T : Tables V) (y : I → Hue) :
    weightAt u T y = ∑ f ∈ T, if f ∘ u = y then (1:ℤ) else 0 := by
  rw [weightAt,Finset.sum_boole]

omit [LinearOrder I] in
theorem on_grid {J : Type} [Fintype J] (u : I → V) (T : Tables V)
    (A : J → I → Hue) (P : (I → Hue) → Prop) (φ : (I → Hue) → ℤ)
    (inj : Injective A) (pin : ∀ x, P (A x))
    (total : ∀ f ∈ T, P (f ∘ u) → ∃ x, A x = f ∘ u) :
    ∑ x, φ (A x) * weightAt u T (A x) =
    ∑ f ∈ T.filter (fun f => P (f ∘ u)), φ (f ∘ u) := by
  simp only [weight_sum,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f a
  by_cases e : P (f ∘ u)
  · obtain ⟨x,d⟩ := total f a e
    rw [ite_eq_left e,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · rw [ite_eq_left d.symm,mul_one,d]
    intro z _ q
    rw [ite_eq_right (fun t => q (inj (t.symm.trans d.symm))),mul_zero]
  rw [ite_eq_right e]
  apply Finset.sum_eq_zero
  intro x _
  rw [ite_eq_right (fun t : f ∘ u = A x => e (t.symm ▸ pin x)),mul_zero]

theorem grid_zero {J : Type} [Fintype J] (z : diskOrderOn E u) (m : Flexible E T)
    (d : i < j) (e : j < k) (g : k < l) (h : alt w i j k l)
    (A : J → I → Hue) (inj : Injective A) (pin : ∀ x, pins w i j (A x))
    (total : ∀ f ∈ T, pins w i j (f ∘ u) → ∃ x, A x = f ∘ u) :
    ∑ x, product4 i j k l (A x) * weightAt u T (A x) = 0 := by
  rw [on_grid u T A _ _ inj pin total]
  exact pinned_zero z m d e g h

end Frontier

end Xinghan.Plane
