import RimProbeMassInk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

variable [Fintype V]

def phaseBit (R : V → V → Prop) (S : Finset V) (x : V) (f : V → Hue) : Bool :=
  decide (shadeLoad R S x f q2 % 2 = 1)

lemma MaximalNet.total_even (z : MaximalNet R S) :
    2 ∣ vertexMass R S (fun _ => true) := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  rw [vertexMass.count z.toCriticalNet h m]
  simpa [bitMass] using darts_even z.toCriticalNet h m

theorem FullFan.odd_pair (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∘ p = lockB) (v : Proper (omitAt R x) f)
    (i : d ≠ q2) : shadeLoad R S x f q2 % 2 + shadeLoad R S x f d % 2 = 1 := by
  have s (a : Hue) (m : a = q1 ∨ a = q3) :
       2 ∣ (5 + shadeLoad R S x f q2 + shadeLoad R S x f a) := by
    have e := z.even_mass (h.minor_cut z.toCriticalNet u v m)
    have n : a ≠ q2 := by rcases m with rfl|rfl <;> decide
    rw [rimMinor.mass _ _ _ _ n,h.card z.toCriticalNet] at e
    exact e
  have l := s q1 (.inl rfl)
  have r := s q3 (.inr rfl)
  have t := z.total_even
  rw [all_load _ _ f x,h.card z.toCriticalNet] at t
  rcases (by decide : ∀ d : Hue, d ≠ q2 → d = q0 ∨ d = q1 ∨ d = q3) d i with
    rfl|rfl|rfl <;> omega

theorem FullFan.phase_change (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∘ p = lockB) (v : Proper (omitAt R x) f) (l : pulse f g x) :
    phaseBit R S x g = !phaseBit R S x f := by
  have t := h.odd_pair z u v (by decide : q3 ≠ q2)
  unfold phaseBit
  rw [← shadeLoad.go R S l]
  by_cases e : shadeLoad R S x f q2 % 2 = 1
  · simp [e,show shadeLoad R S x f q3 % 2 ≠ 1 by omega]
  simp [e,show shadeLoad R S x f q3 % 2 = 1 by omega]

theorem FullFan.phase_same (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∘ p = lockB) (v : Proper (omitAt R x) f)
    (r : g ∘ p = lockB) (s : Proper (omitAt R x) g) (w : fixedHue x f g d) :
    phaseBit R S x f = phaseBit R S x g := by
  unfold phaseBit
  have t := shadeLoad.eq R S w
  by_cases i : d = q2
  · subst d
    rw [t]
  have a := h.odd_pair z u v i
  have b := h.odd_pair z r s i
  rw [show shadeLoad R S x f q2 % 2 = shadeLoad R S x g q2 % 2 by omega]
end Frontier

end Xinghan.Plane
