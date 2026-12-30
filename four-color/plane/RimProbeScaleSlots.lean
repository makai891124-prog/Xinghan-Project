import RimProbeScaleThree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable {M : V → Fin 5 → Prop} {u : Fin 6 → V}

theorem EvenTape.six_extra (t : EvenTape R x p M B) (z : CriticalNet R S)
    (f : fullFork M R x a) (g : FullFan R a u) (w : ∀ b, R a b → b ≠ x) :
    3 ≤ (extraSlots (farSet S x a B)).card := by
  obtain ⟨b,r,l⟩ := t.uncovered z f g w
  obtain ⟨k,v⟩ := t.moves_thrice f r (w _ r) l
  obtain ⟨y,_,d⟩ := t.five_neighbours f
  have m (i : Fin 5) (m₁ : i ≠ k) (m₂ : i ≠ k+1) : i ∈ extraSlots (farSet S x a B) := by
    have e : R a (y i) := (d i).1.elim (fun c => c.2.2) (fun c => z.simple.back _ _ c.2.2)
    have p := farSet.hit t z f r (w _ r) (v i m₁ m₂)
    have q := farSet.hit t z f e (w _ e) ((d i).2.2 i.val |>.mpr (halfHour.of_val i))
    have j : b ≠ y i := by
      intro w
      rw [w] at l
      exact l ⟨_,(d i).2.1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.one_lt_card.mpr ⟨_,p,_,q,j⟩⟩
  let L := Finset.univ \ ({k,k+1} : Finset (Fin 5))
  have q₁ : L ⊆ extraSlots (farSet S x a B) := by
    intro i h
    have n := (Finset.mem_sdiff.mp h).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
    exact m _ n.1 n.2
  have c := Finset.card_le_card q₁
  have d := Finset.card_insert_le k ({k+1} : Finset (Fin 5))
  rw [Finset.card_singleton] at d
  unfold L at c
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at c
  omega
end Frontier

end Xinghan.Plane
