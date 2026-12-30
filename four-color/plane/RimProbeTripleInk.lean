import RimProbeTripleCross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Spin Kempe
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

lemma sameInk.refl (N : ℕ → Fin 3 → V → Hue) (x : V) (n : ℕ) (c : Hue) (i : Fin 3) :
    sameInk N x n c i i := fun _ _ => Iff.rfl

lemma sameInk.symm (l : sameInk N x d c₀ u₁ u₂) : sameInk N x d c₀ u₂ u₁ :=
  fixedHue.symm l

lemma sameInk.trans (l : sameInk N x d c₀ u₁ u₂) (r : sameInk N x d c₀ u₂ u₃) :
    sameInk N x d c₀ u₁ u₃ := fixedHue.trans l r

lemma footprint.diff (b : footprint S x (N d u₁) (N d u₂)) : u₁ ≠ u₂ := by
  obtain ⟨a,_,_,e⟩ := b
  exact fun w => e (by rw [w])

lemma four_plain : ∀ a : Hue, a = q0 ∨ a = q1 ∨ a = q2 ∨ a = q3 := by decide

lemma ink_clash : ∀ a b c : Hue, (a = q1 ↔ b = q1) ∧ (a = q3 ↔ c = q3) ∧
    (a = q0 ↔ b = q0) ∧ (a = q0 ↔ c = q0) ∧ (b = q2 ↔ c = q2) →
    (a = b ∧ a = c) ∨ (a = q2 ∧ b = q3 ∧ c = q1) := by
  rintro a b c ⟨l,r,e,h,t⟩
  rcases four_plain a with m|m|m|m
  · exact .inl ⟨m.trans (e.mp m).symm,m.trans (h.mp m).symm⟩
  · have u := l.mp m
    have v : c = q1 := by
      rcases four_plain c with y|y|y|y
      · exact False.elim ((by decide : q1 ≠ q0) (m.symm.trans (h.mpr y)))
      · exact y
      · exact False.elim ((by decide : q1 ≠ q2) (u.symm.trans (t.mpr y)))
      exact False.elim ((by decide : q1 ≠ q3) (m.symm.trans (r.mpr y)))
    exact .inl ⟨m.trans u.symm,m.trans v.symm⟩
  · by_cases k : b = q2
    · exact .inl ⟨m.trans k.symm,m.trans (t.mp k).symm⟩
    refine .inr ⟨m,?_,?_⟩
    · rcases four_plain b with y|y|y|y
      · exact False.elim ((by decide : q2 ≠ q0) (m.symm.trans (e.mpr y)))
      · exact False.elim ((by decide : q2 ≠ q1) (m.symm.trans (l.mpr y)))
      · exact False.elim (k y)
      exact y
    rcases four_plain c with y|y|y|y
    · exact False.elim ((by decide : q2 ≠ q0) (m.symm.trans (h.mpr y)))
    · exact y
    · exact False.elim (k (t.mpr y))
    exact False.elim ((by decide : q2 ≠ q3) (m.symm.trans (r.mpr y)))
  have u := r.mp m
  have v : b = q3 := by
    rcases four_plain b with y|y|y|y
    · exact False.elim ((by decide : q3 ≠ q0) (m.symm.trans (e.mpr y)))
    · exact False.elim ((by decide : q3 ≠ q1) (m.symm.trans (l.mpr y)))
    · exact False.elim ((by decide : q3 ≠ q2) (u.symm.trans (t.mp y)))
    exact y
  exact .inl ⟨m.trans v.symm,m.trans u.symm⟩

lemma ink_zero : ∀ c : Hue, c ≠ q2 → c ≠ q3 → c ≠ q1 → c = q0 := by decide

open Classical

lemma MaximalNet.triangle_away (z : MaximalNet R S) (e : a ∈ S) (x : V) :
    ∃ b c, b ≠ x ∧ c ≠ x ∧ R a b ∧ R a c ∧ R b c := by
  obtain ⟨u,h,v,k,l⟩ := Finset.one_lt_card.mp
    (show 1 < (friends R S a).card from lt_of_lt_of_le (by decide) (at_least_five z.toCriticalNet e))
  have d : ∃ b, b ≠ x ∧ R a b := by
    by_cases p : u = x
    · exact ⟨v,p ▸ l.symm,(friend_mem.mp k).2⟩
    exact ⟨u,p,(friend_mem.mp h).2⟩
  obtain ⟨b,h,k⟩ := d
  obtain ⟨c,p,o⟩ := z.other k x
  exact ⟨b,c,h,o,k,p.1,p.2⟩
end Frontier

end Xinghan.Plane
