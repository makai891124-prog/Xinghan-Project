import RimProbeGridColour

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

variable {n m : ℕ} {g h : ℕ → S}

/-- A complete fan yields a path between two different common
    neighbours of the marked endpoints, with exactly n-2 steps. -/
theorem FullFan.around {q : Fin n → V} (a : FullFan R x.val q)
    (u : Neighbours R) (s : CoversNames R S) (r : R x y) (b : 3 ≤ n) :
    ∃ g : ℕ → S, nearStrip R x y g (n-2) ∧ g 0 ≠ g (n-2) ∧
      R x (g 0) ∧ R y (g 0) ∧ R x (g (n-2)) ∧ R y (g (n-2)) := by
  obtain ⟨i,t⟩ := a.full _ r
  let g : ℕ → S := fun k => ⟨q (rimOffset i (k+1)),(s _ _ (a.spoke _)).2⟩
  have edge (k : ℕ) (h : k < n-2) : R (g k) (g (k+1)) :=
    a.circle_step (x:=x) i (k:=k+1) (by omega)
  refine ⟨g,⟨?_,edge⟩,?_,a.spoke _,?_,a.spoke _,?_⟩
  · intro k h
    refine ⟨.inl (a.spoke _),fun e => u.diff _ _ (a.spoke _) (congrArg Subtype.val e).symm,?_⟩
    intro e
    apply rimOffset.separate i (k:=k+1) (j:=0) (by omega) (by omega) (by omega)
    rw [rimOffset.zero]
    exact a.inj ((congrArg Subtype.val e).trans t.symm)
  · intro e
    exact rimOffset.separate i (k:=1) (j:=n-2+1) (by omega) (by omega)
      (by omega) (a.inj (congrArg Subtype.val e))
  · have e := a.circle_step (x:=x) i (k:=0) (by omega)
    rw [rimOffset.zero,t] at e
    exact e
  have e := a.circle_step (x:=x) i (k:=n-2+1) (by omega)
  rw [show n-2+1+1 = n by omega,rimOffset.last,t] at e
  exact u.back _ _ e
end Frontier

end Xinghan.Plane
