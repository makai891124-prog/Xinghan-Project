import RimProbeScaleStep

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

def fiveAfter (s : Fin 6) (j : Fin 5) : Fin 6 := s + ⟨j.val+1,by omega⟩

lemma fiveAfter.range (s t : Fin 6) (e : t ≠ s) : ∃ j, fiveAfter s j = t := by
  unfold fiveAfter
  have q : ∀ s t : Fin 6, t ≠ s → ∃ j : Fin 5, s+⟨j.val+1,by omega⟩=t := by decide
  exact q s t e

lemma rimNext.six_block {w : Fin 6 → Fin 5} (d : Surjective w)
    (e : ∀ i, rimNext (w i) (w (i+1))) : False := by
  have n : ¬Injective w := by
    intro i
    have m := Fintype.card_le_of_injective w i
    simp at m
  unfold Injective at n
  push Not at n
  obtain ⟨r,s,h,m⟩ := n
  have l : Surjective (w ∘ fiveAfter r) := by
    intro y
    obtain ⟨i,rfl⟩ := d y
    by_cases k : i=r
    · obtain ⟨j,p⟩ := fiveAfter.range r s m.symm
      exact ⟨j,by rw [comp_apply,p,k,h]⟩
    obtain ⟨j,p⟩ := fiveAfter.range r i k
    exact ⟨j,by rw [comp_apply,p]⟩
  have i := Finite.injective_iff_surjective.mpr l
  have j : ∀ k : Fin 5, k ≠ 4 → rimNext ((w ∘ fiveAfter r) k) ((w ∘ fiveAfter r) (k+1)) := by
    intro k t
    have y : fiveAfter r (k+1) = fiveAfter r k + 1 :=
      (by unfold fiveAfter;decide : ∀ r k, k ≠ 4 → fiveAfter r (k+1) = fiveAfter r k + 1) r k t
    rw [comp_apply,comp_apply,y]
    exact e _
  have a := rimNext.path i (j 0 (by decide)) (j 1 (by decide)) (j 2 (by decide)) (j 3 (by decide))
  have r₅ := e (fiveAfter r 4)
  rw [(by unfold fiveAfter;decide : ∀ r, fiveAfter r 4+1=r) r] at r₅
  have h₁ := e r
  rw [show r+1 = fiveAfter r 0 by rfl] at h₁
  have symm {i j} (p : rimNext i j) : rimNext j i := Or.symm p
  exact r₅.no_triangle h₁ (symm a)
end Frontier

end Xinghan.Plane
