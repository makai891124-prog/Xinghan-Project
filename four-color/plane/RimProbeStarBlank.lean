import RimProbeStarCap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {x : V}

lemma free_slot_equal (h : ∀ f ∈ T, ∀ c : Hue, resetAt f x c ∈ T)
    (c d : Hue) :
    (T.filter (fun f => f x = c)).card = (T.filter (fun f => f x = d)).card := by
  have k (a b : Hue) : (T.filter (fun f => f x = a)).card ≤
      (T.filter (fun f => f x = b)).card := by
    apply Finset.card_le_card_of_injOn (fun f => resetAt f x b)
    · intro f s
      exact Finset.mem_filter.mpr ⟨h f (Finset.mem_filter.mp s).1 b,by simp [resetAt]⟩
    intro f u g y e
    funext w
    by_cases r : w = x
    · subst w
      exact (Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp y).2.symm
    simpa only [resetAt,ite_eq_right r] using congrFun e w
  exact le_antisymm (k c d) (k d c)

theorem free_slot_four (h : ∀ f ∈ T, ∀ c : Hue, resetAt f x c ∈ T) :
    T.card = 4 * (T.filter (fun f => f x = q0)).card := by
  have e : (∑ c : Hue, (T.filter (fun f => f x = c)).card) =
      ∑ _ : Hue, (T.filter (fun f => f x = q0)).card :=
    Finset.sum_congr rfl (fun c _ => free_slot_equal h c q0)
  have y : Fintype.card Hue = 4 := by
    change Fintype.card (Bool × Bool) = 4
    rw [Fintype.card_prod,Fintype.card_bool]
  rw [Finset.sum_const,Finset.card_univ,y,smul_eq_mul] at e
  rw [← e]
  have f (c : Hue) : (T.filter (fun f => f x = c)).card =
      ∑ f ∈ T, if f x = c then (1:ℕ) else 0 := by simp
  rw [show (∑ c : Hue, (T.filter (fun f => f x = c)).card) =
    ∑ c : Hue, ∑ g ∈ T, if g x = c then (1:ℕ) else 0 from
      Finset.sum_congr rfl (fun c _ => f c)]
  rw [Finset.sum_comm]
  simp

end Frontier

end Xinghan.Plane
