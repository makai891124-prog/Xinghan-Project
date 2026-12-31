import RimProbeCutHinge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

variable {e : V × V} {p q w : V → Bool}

variable {a c d : V} {r s : Hue}

def hingeSlice (E : Finset (V × V)) (x : V → Bool) (e : V × V) (c d : V) (r : Hue) :=
  (missedOnly E x e).filter fun w => hingeBits e.1 c d w = r

lemma hingeSlice.card_le (h : p ∈ hingeSlice E x e c d r)
    (k : q ∈ hingeSlice E x e c d s) :
    (hingeSlice E x e c d r).card ≤ (hingeSlice E x e c d s).card := by
  obtain ⟨m,g⟩ := Finset.mem_filter.mp h
  obtain ⟨n,b⟩ := Finset.mem_filter.mp k
  refine Finset.card_le_card_of_injOn (fun w => shadeMix w (shadeMix p q)) ?_ ?_
  · intro w u
    obtain ⟨t,v⟩ := Finset.mem_filter.mp u
    exact Finset.mem_filter.mpr ⟨missedOnly.slide m n t,
      (hingeBits.slide (v.trans g.symm) q).trans b⟩
  exact fun _ _ _ _ o => (shadeMix.cancel _ _ _).mp o

theorem hingeSlice.four (h : ∀ r, (hingeSlice E x e c d r).Nonempty) (s : Hue) :
    (missedOnly E x e).card = 4*(hingeSlice E x e c d s).card := by
  have t (r) : (hingeSlice E x e c d r).card = (hingeSlice E x e c d s).card := by
    obtain ⟨p,k⟩ := h r
    obtain ⟨q,l⟩ := h s
    exact Nat.le_antisymm (hingeSlice.card_le k l) (hingeSlice.card_le l k)
  have v := Finset.sum_card_fiberwise_eq_card_filter (missedOnly E x e) Finset.univ
    (hingeBits e.1 c d)
  change (∑ r, (hingeSlice E x e c d r).card) = _ at v
  rw [Finset.sum_congr rfl (fun r _ => t r),Finset.sum_const] at v
  simpa [Hue] using v.symm
end Frontier

end Xinghan.Plane
