import RimProbeTwinLink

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


variable [Fintype V]

variable {l r₀ : Hue}

theorem FullFan.touch_boundary (h : FullFan R x p) (z : MaximalNet R S)
    (s : Fin 5) (m : ∀ i, i ≠ s → (friends R S (p i)).card = 6)
    (n : (holes R x).card < 2880) (u : f ∈ holes R x)
    (a : l ≠ r₀) (b : v ≠ x) (d : Two f l r₀ v) :
    ∃ j, Link (omitAt R x) f l r₀ v (p j) := by
  obtain ⟨q,k⟩ := h.all_joints z
  have t := h.joint_views z.toCriticalNet k
  have o : Surjective (f ∘ p) := by
    have e : ringShift p 0 = p := funext fun i => congrArg p (zero_add i)
    have y := (t.sealed 0).full _ u
    rwa [e] at y
  obtain ⟨i,ei⟩ := o l
  obtain ⟨j,ej⟩ := o r₀
  have w : ∃ i, i ≠ s ∧ Two f l r₀ (p i) := by
    by_cases c : i = s
    · refine ⟨j,?_,Or.inr ej⟩
      intro e
      exact a (ei.symm.trans ((congrArg (f ∘ p) (c.trans e.symm)).trans ej))
    exact ⟨i,c,Or.inl ei⟩
  obtain ⟨j,e,y⟩ := w
  exact h.twin_link z k (i:=j-1) (by rw [sub_add_cancel];exact m _ e) n u
    (by rwa [sub_add_cancel]) a b d

end Frontier

end Xinghan.Plane
