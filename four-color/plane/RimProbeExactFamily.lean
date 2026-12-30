import RimProbeExactMarch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}

variable {τ : Bool}

def returnTen (R : V → V → Prop) (x : V) (p : Fin 5 → V) (f : V → Hue) :=
  chronicle R x p f 10

theorem FullFan.return_permute
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (β : Fin 5 → Bool) (τ : Bool) :
    let U := shadeRows R S x p q β τ
    U.image (returnTen R x p) = U := by
  let U := shadeRows R S x p q β τ
  have i : Set.InjOn (returnTen R x p) ↑U := by
    intro f t g u e
    exact h.book_inj z.toCriticalNet k (shade_mem.mp t).1 (shade_mem.mp u).1 10 e
  apply Finset.eq_of_subset_of_card_le
  · intro g d
    obtain ⟨f,e,rfl⟩ := Finset.mem_image.mp d
    exact (h.shade_ten z k e).1
  exact le_of_eq (Finset.card_image_iff.mpr i).symm

theorem FullFan.return_sum
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (β : Fin 5 → Bool) (τ : Bool) (L : (V → Hue) → ℤ) :
    ∑ f ∈ shadeRows R S x p q β τ, L (returnTen R x p f) =
      ∑ f ∈ shadeRows R S x p q β τ, L f := by
  have t := h.return_permute z k β τ
  have u : Set.InjOn (returnTen R x p) ↑(shadeRows R S x p q β τ) := by
    intro f t g u e
    exact h.book_inj z.toCriticalNet k (shade_mem.mp t).1 (shade_mem.mp u).1 10 e
  rw [← Finset.sum_image u,t]

theorem FullFan.return_cross
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (β : Fin 5 → Bool) (τ : Bool) (L : (V → Hue) → ℤ) :
    (∑ f ∈ shadeRows R S x p q β τ, (L f - L (returnTen R x p f))^2) =
    2 * ∑ f ∈ shadeRows R S x p q β τ, L f * (L f - L (returnTen R x p f)) := by
  have e := h.return_sum z k β τ (fun f => L f ^ 2)
  rw [Finset.mul_sum]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have y := sub_eq_zero.mpr e
  rw [← Finset.sum_sub_distrib] at y
  refine Eq.trans ?_ y
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Frontier

end Xinghan.Plane
