import RimProbeGaugeCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

variable {M : (Fin 5 → Bool) → ℤ}

variable [Fintype V]

theorem FullFan.no_short_cut (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (a : 0 < viewMass (holes R x) p (afterJoint q) β)
    (b : 0 < viewMass (holes R x) p (afterJoint q) γ)
    (w : ∀ l : Fin 5, l ≠ i → l ≠ j → ((γ (l-1) = β (l-1)) ↔ γ l = β l)) :
    β = γ ∨ β = oppositeBits γ := by
  obtain ⟨l,d,e,r⟩ := m i j
  exact h.sign_cut z k t r a b (w _ d e)

theorem FullFan.under_sixty (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (a : 0 < viewMass (holes R x) p (afterJoint q) β) :
    closedWord (holes R x) p (afterJoint q) β := by
  intro i b
  obtain ⟨j,d,e,r⟩ := m i (i+1)
  have l : j-1 ≠ i := fun v => e (by rw [← v,sub_add_cancel])
  have y := h.two_signs z k t r a b (by simp [changeBit,l]) (by simp [changeBit,d])
  exact apart_change β i y.symm

theorem FullFan.short_change (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (a : 0 < viewMass (holes R x) p (afterJoint q) β)
    (b : 0 < viewMass (holes R x) p (afterJoint q) γ)
    (w : ∀ l, l ≠ i → l ≠ i+1 → γ l = β l) : β = γ := by
  have e : (β = γ ∨ β = oppositeBits γ) := by
    apply h.no_short_cut z k t m a b (i:=i) (j:=i+2)
    intro l u v
    by_cases q : γ (i+1) = β (i+1)
    · have p : l-1 ≠ i+1 := fun h => v (by rw [show i+2 = i+1+1 by rw [add_assoc];rfl,← h,sub_add_cancel])
      have y : γ l = β l := by
        by_cases j : l = i+1
        · rwa [j]
        exact w _ u j
      by_cases j : l-1 = i
      · have j' : l = i+1 := by rw [← j,sub_add_cancel]
        have x := h.under_sixty z k t m a i
        by_cases s : β = γ
        · simp [s]
        exfalso
        rw [changeBit_only s (fun r e => by
          by_cases r' : r = i+1
          · rw [r',q]
          exact (w _ e r').symm)] at x
        exact x b
      exact iff_of_true (w _ j p) y
    have p : l-1 ≠ i+1 := fun h => v (by rw [show i+2 = i+1+1 by rw [add_assoc];rfl,← h,sub_add_cancel])
    by_cases j : l = i+1
    · rw [j,add_sub_cancel_right]
      exact iff_of_false (fun d => by
        have y := h.under_sixty z k t m a (i+1)
        have e : β ≠ γ := fun f => q (by rw [f])
        rw [changeBit_only e (fun r f => by
          by_cases g : r = i
          · rw [g,d]
          exact (w _ g f).symm)] at y
        exact y b) q
    exact iff_of_true (w _ (fun f => j (by rw [← f,sub_add_cancel])) p) (w _ u j)
  rcases e with rfl|e
  · rfl
  have y := w (i+2) (by simp) (by simp)
  rw [e,oppositeBits] at y
  simp at y
end Frontier

end Xinghan.Plane
