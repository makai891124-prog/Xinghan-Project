import RimProbeStarAcross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

theorem SealedDisk.across (z : SealedDisk E p T) (σ : Hue ≃ Hue) (B : Fin 5 → Bool)
    (t : ∀ x, (σ (w₁ x)).1 = true ↔ x = i ∨ x = j)
    (s : otherArc i j (fun a => B a = true)) (h : B k = false) (d : (σ (w₁ k)).1 = false)
    (r : ∀ a, (if B a = true then invert false (σ (w₁ a)) else σ (w₁ a)) = σ (w₂ a))
    (u : ∀ a, ∃ y, (y = a ∨ y = a+1) ∧ (σ (w₁ y)).1 = false ∧
      ∀ c : Hue, (if B y = true then laneSwap (σ c) else σ c) = σ (π a c)) :
    Across E p T w₁ w₂ π := by
  let F := sideMove E p (fun a => B a = true)
  refine ⟨fun f => σ.symm ∘ F (σ ∘ f),?_,fun f m q => ?_⟩
  · intro f g e
    have l : F (σ ∘ f) = F (σ ∘ g) := funext fun v => σ.symm.injective (congrFun e v)
    exact funext fun v => σ.injective (congrFun ((sideUndo E p _).injective l) v)
  have b : twoPosts i j (σ ∘ w₁) := t
  have o : (σ ∘ f) ∘ p = σ ∘ w₁ := congrArg (σ ∘ ·) q
  have n := z.rename σ f m
  obtain ⟨a,e,_⟩ := z.move b s (k:=k) (by simp [h]) d n o
  refine ⟨z.rename _ _ a,funext fun l => ?_,fun l v g => ?_⟩
  · apply σ.injective
    change σ (σ.symm _) = _
    rw [σ.apply_symm_apply]
    have c := congrFun e l
    by_cases j : B l = true
    · rw [comp_apply,untilAt,ite_eq_left j] at c
      exact c.trans ((ite_eq_left j).symm.trans (r l))
    rw [comp_apply,untilAt,ite_eq_right j] at c
    exact c.trans ((ite_eq_right j).symm.trans (r l))
  obtain ⟨y,h₁,h₂,h₃⟩ := u l
  have y₁ : closedAt E (p y) v := h₁.elim (fun a => a.symm ▸ g.1) (fun a => a.symm ▸ g.2)
  have w := z.closed_move b s n o h₂ y₁
  apply σ.injective
  change σ (σ.symm _) = _
  rw [σ.apply_symm_apply]
  by_cases j : B y = true
  · rw [ite_eq_left j] at w
    exact w.trans ((ite_eq_left j).symm.trans (h₃ _))
  rw [ite_eq_right j] at w
  exact w.trans ((ite_eq_right j).symm.trans (h₃ _))

end Frontier

end Xinghan.Plane
