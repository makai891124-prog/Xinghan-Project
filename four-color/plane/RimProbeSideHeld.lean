import RimProbeSideThree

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


omit [Fintype V] in
lemma FullFan.holdBoth (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = lockB) (m : noFloat R S x p f q0 d) (r : d = q1 ∨ d = q3) :
    pairCost R (S.erase x) f q0 d ≤ 4 := by
  have c : heldBy R S x f q0 d {p 1,p 3} := by
    intro D e w
    obtain ⟨i,j⟩ := m.meets D e w
    have v : Two (f ∘ p) q0 d i := e.inside j
    rw [t] at v
    have a : i=1 ∨ rimNext i 1 ∨ i=3 ∨ rimNext i 3 :=
      (by unfold Two rimNext; decide : ∀ i d, d=q1 ∨ d=q3 → Two lockB q0 d i →
        i=1 ∨ rimNext i 1 ∨ i=3 ∨ rimNext i 3) _ _ r v
    rcases or_assoc.symm.mp a with a|a
    · exact ⟨p 1,by simp,h.root_step z t e j (.inl rfl) a⟩
    exact ⟨p 3,by simp,h.root_step z t e j (.inl rfl) a⟩
  have a := pair_bound_by z c
  have e := Finset.card_insert_le (p 1) ({p 3} : Finset V)
  rw [Finset.card_singleton] at e
  omega

def anchoredCosts (C : Hue → Hue → ℤ) (H : Hue → Hue → Prop) : Prop :=
  (H q0 q1 → C q0 q1 ≤ 4) ∧ (H q2 q3 → C q2 q3 ≤ 2) ∧
  (H q0 q3 → C q0 q3 ≤ 4) ∧ (H q1 q2 → C q1 q2 ≤ 2) ∧
  (H q0 q2 → C q0 q2 ≤ 2) ∧ (H q1 q3 → C q1 q3 ≤ 2)

theorem FullFan.anchored (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (l : f ∘ p = lockB) :
    anchoredCosts (pairCost R (S.erase x) f) (noFloat R S x p f) :=
  ⟨fun v => h.holdBoth z l v (.inl rfl),
    fun v => h.two_unique z u l v.meets (i:=2) (j:=4) (by decide) (by decide) (by decide),
    fun v => h.holdBoth z l v (.inr rfl),
    fun v => h.two_unique z u l v.meets (i:=0) (j:=2) (by decide) (by decide) (by decide),
    fun v => h.one_root z l v.meets (i:=2) (.inr rfl) (by unfold Two rimNext;decide),
    fun v => h.one_root z l v.meets (i:=0) (.inl rfl) (by unfold Two rimNext;decide)⟩
end Frontier

end Xinghan.Plane
