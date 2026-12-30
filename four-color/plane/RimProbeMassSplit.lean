import RimProbeMassSheet

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {τ : Bool} {γ : Fin 5 → Bool}

lemma shade_sum (R : V → V → Prop) (S : Finset V) (x : V) (p q : Fin 5 → V)
    (β : Fin 5 → Bool) (τ : Bool) :
    (shadeRows R S x p q β τ).card + (shadeRows R S x p q β (!τ)).card =
    (clockRows R x p q β 0).card := by
  unfold shadeRows
  have l : (clockRows R x p q β 0).filter (fun f => phaseBit R S x f = !τ) =
      (clockRows R x p q β 0).filter (fun f => ¬phaseBit R S x f = τ) := by
    ext f
    rw [Finset.mem_filter,Finset.mem_filter]
    cases τ <;> cases phaseBit R S x f <;> simp
  rw [l]
  exact Finset.card_filter_add_card_filter_not (fun f => phaseBit R S x f = τ)

theorem FullFan.shade_le
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) (τ : Bool) :
    (shadeRows R S x p q β τ).card ≤ (shadeRows R S x p q (oppositeBits β) (!τ)).card := by
  apply Finset.card_le_card_of_injOn (fun f => chronicle R x p f 5)
  · exact fun f a => h.shade_five z k a
  intro f u g v e
  exact h.book_inj z.toCriticalNet k (shade_mem.mp u).1 (shade_mem.mp v).1 5 e

theorem FullFan.shade_symm
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) (τ : Bool) :
    (shadeRows R S x p q β τ).card = (shadeRows R S x p q (oppositeBits β) (!τ)).card := by
  refine le_antisymm (h.shade_le z k _ _) ?_
  have v := h.shade_le z k (oppositeBits β) (!τ)
  rw [show oppositeBits (oppositeBits β) = β by funext a; simp [oppositeBits],Bool.not_not] at v
  exact v

theorem FullFan.shade_two
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (shadeRows R S x p q β τ).Nonempty) : 2 ≤ (shadeRows R S x p q β τ).card := by
  obtain ⟨f,u⟩ := t
  obtain ⟨v,e⟩ := h.shade_ten z k u
  exact Finset.one_lt_card.mpr ⟨_,v,_,u,e⟩

theorem FullFan.shade_unique
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (r : viewMass (holes R x) p (afterJoint q) β < 16)
    (u : f ∈ clockRows R x p q β 0) (v : g ∈ clockRows R x p q β 0) :
    phaseBit R S x f = phaseBit R S x g := by
  by_contra t
  have l : phaseBit R S x g = !phaseBit R S x f := by
    revert t
    cases phaseBit R S x g <;> cases phaseBit R S x f <;> decide
  have a := h.shade_two z k ⟨f,shade_mem.mpr ⟨u,rfl⟩⟩
  have b := h.shade_two z k ⟨g,shade_mem.mpr ⟨v,l⟩⟩
  have w := h.clock_size z.toCriticalNet k β 0
  have e := shade_sum R S x p q β (phaseBit R S x f)
  omega
end Frontier

end Xinghan.Plane
