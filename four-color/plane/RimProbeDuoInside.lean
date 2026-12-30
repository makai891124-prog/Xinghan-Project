import RimProbeDuoSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y v : V} {S : Finset V}
variable {p q : Fin 5 → V} {f : V → Hue}

def intoDuo (x y v : V) : Bool ⊕ V :=
  if v=x then .inl false else if v=y then .inl true else .inr v

lemma intoDuo.here : intoDuo x y x = .inl false := by simp [intoDuo]
lemma intoDuo.there (e : y ≠ x) : intoDuo x y y = .inl true := by simp [intoDuo,e]
lemma intoDuo.other (e : v ∉ duoSet x p) : intoDuo x (p 1) v = .inr v := by
  obtain ⟨a,b⟩ := not_or.mp (mt in_duo.mpr e)
  simp [intoDuo,a,b]

variable [Fintype V]

theorem FiveDuo.inside (h : FiveDuo R S x p q)
    (r : v ∈ duoSet x p) (a : R v y) :
    putTwo (outOf R (duoSet x p)) (duoSix p q) (intoDuo x (p 1) v) (intoDuo x (p 1) y) := by
  have d := intoDuo.there (h.graph.simple.diff _ _ (h.fan.spoke 1)).symm
  have g (i) := intoDuo.other (h.far i)
  rcases in_duo.mp r with t|t <;> subst v
  · rw [intoDuo.here]
    obtain ⟨i,rfl⟩ := h.fan.full _ a
    match i with
    | 0 => rw [show intoDuo x (p 1) (p 0) = .inr (p 0) from g 5];exact Or.inl rfl
    | 1 => rw [d];exact (by decide : false ≠ true)
    | 2 => rw [show intoDuo x (p 1) (p 2) = .inr (p 2) from g 2];exact Or.inr (.inr (.inr rfl))
    | 3 => rw [show intoDuo x (p 1) (p 3) = .inr (p 3) from g 1];exact Or.inr (.inr (.inl rfl))
    | 4 => rw [show intoDuo x (p 1) (p 4) = .inr (p 4) from g 0];exact Or.inr (.inl rfl)
  rw [d]
  rcases outer_five h.fan (by decide) h.graph h.off h.middle a with rfl|rfl|rfl|rfl|rfl
  · rw [show intoDuo x (p 1) (q 1) = .inr (q 1) from g 4]
    exact Or.inr (.inr (.inl rfl))
  · rw [show intoDuo x (p 1) (q (1+1)) = .inr (q (1+1)) from g 3]
    exact Or.inr (.inl rfl)
  · rw [intoDuo.here];exact (by decide : true ≠ false)
  · rw [show intoDuo x (p 1) (p (1-1)) = .inr (p (1-1)) from g 5]
    exact Or.inr (.inr (.inr rfl))
  rw [show intoDuo x (p 1) (p (1+1)) = .inr (p (1+1)) from g 2]
  exact Or.inl rfl
end Frontier

end Xinghan.Plane
