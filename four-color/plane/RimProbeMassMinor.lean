import RimProbeMassCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

def rimMinor (x : V) (f : V → Hue) (d : Hue) (v : V) : Bool :=
  decide (v = x ∨ f v = q2 ∨ f v = d)

lemma rimMinor.off (f : V → Hue) (t : a ≠ x) (d : Hue) :
    rimMinor x f d a = decide (f a = q2 ∨ f a = d) := by
  simp [rimMinor,t]

lemma inner_mix (u : Proper (omitAt R x) f) (i : omitAt R x a b)
    (j : omitAt R x b c) (l : omitAt R x c a) (r : d = q1 ∨ d = q3) :
    ¬ (rimMinor x f d a = rimMinor x f d b ∧ rimMinor x f d b = rimMinor x f d c) := by
  rw [rimMinor.off _ i.1,rimMinor.off _ j.1,rimMinor.off _ l.1]
  have z : ∀ d a b c : Hue, d = q1 ∨ d = q3 → a ≠ b → b ≠ c → c ≠ a →
      ¬(decide (a = q2 ∨ a = d) = decide (b = q2 ∨ b = d) ∧
      decide (b = q2 ∨ b = d) = decide (c = q2 ∨ c = d)) := by decide
  exact z _ _ _ _ r (u i) (u j) (u l)

lemma FullFan.rim_mix (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∘ p = lockB) (i : R x a) (j : R a b) (l : R b x)
    (r : d = q1 ∨ d = q3) : ¬(rimMinor x f d a = true ∧ rimMinor x f d b = true) := by
  rw [rimMinor.off _ (z.simple.diff _ _ i).symm,rimMinor.off _ (z.simple.diff _ _ l)]
  obtain ⟨s,w⟩ := h.full _ i
  rw [← w] at j ⊢
  have m : ∀ s t : Fin 5, ∀ d : Hue, t = s-1 ∨ t = s+1 → d = q1 ∨ d = q3 →
      ¬(decide (lockB s = q2 ∨ lockB s = d) = true ∧
        decide (lockB t = q2 ∨ lockB t = d) = true) := by decide
  have y (j) : f (p j) = lockB j := congrFun u j
  rcases h.close_by z (z.simple.back _ _ l) j with e|e <;> rw [e,y,y]
  · exact m _ _ _ (.inl rfl) r
  exact m _ _ _ (.inr rfl) r

theorem FullFan.minor_cut (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∘ p = lockB) (v : Proper (omitAt R x) f) (r : d = q1 ∨ d = q3) :
    faceCut R (rimMinor x f d) := by
  intro a b c i j k t
  have s : rimMinor x f d x = true := by simp [rimMinor]
  by_cases e : a = x
  · subst a
    exact h.rim_mix z u i j k r ⟨t.1.symm.trans s,t.2.symm.trans (t.1.symm.trans s)⟩
  by_cases w : b = x
  · subst b
    exact h.rim_mix z u j k i r ⟨t.2.symm.trans s,t.1.trans s⟩
  by_cases y : c = x
  · subst c
    exact h.rim_mix z u k i j r ⟨t.1.trans (t.2.trans s),t.2.trans s⟩
  exact inner_mix v ⟨e,w,i⟩ ⟨w,y,j⟩ ⟨y,e,k⟩ r t
end Frontier

end Xinghan.Plane
