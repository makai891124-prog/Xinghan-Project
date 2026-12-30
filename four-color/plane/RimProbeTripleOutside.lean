import RimProbeTripleFoot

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

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

lemma changedPair.shift (r : changedPair T S (ringShift p s) (afterJoint (ringShift q s)) x f i c₀ b₀) :
    changedPair T S p (afterJoint q) x f (s+i) c₀ b₀ := by
  obtain ⟨g,d,v,b,c,e,r'⟩ := r
  refine ⟨g,d,v,funext fun j => ?_,fun j m => ?_,e,r'⟩
  · simpa only [comp_apply,ringShift,show s+(j-s) = j by simp] using congrFun b (j-s)
  have u : j-s ≠ i := fun v => m (by rw [← v];simp)
  simpa only [afterJoint,ringShift,← add_assoc,show s+(j-s)=j by simp] using c (j-s) u


lemma changedPair.rename (r : changedPair T S p y x f i c₀ b₀) (σ : Hue ≃ Hue)
    (a : ∀ f ∈ T, σ ∘ f ∈ T) :
    changedPair T S p y x (σ ∘ f) i (σ c₀) (σ b₀) := by
  obtain ⟨g,d,⟨v,m,u,t⟩,b,c,e,r⟩ := r
  refine ⟨σ ∘ g,a _ d,⟨v,m,u,fun q => t (σ.injective q)⟩,
    funext fun j => congrArg σ (congrFun b j),fun j m => congrArg σ (c j m),
    fun j n => ?_,fun j n => ?_⟩
  · simpa only [comp_apply,Equiv.apply_eq_iff_eq] using e j n
  simpa only [comp_apply,Equiv.apply_eq_iff_eq] using r j n

theorem FiveViews.pair_in (h : FiveViews E p y T) (d : closedWord T p y β)
    (a : f ∈ orbitRows T p y s β) (c : changedPair T S p y x f i c₀ b₀) :
    ∃ g ∈ orbitRows T p y s β, footprint S x f g ∧ fixedHue x f g c₀ ∧ fixedHue x f g b₀ := by
  obtain ⟨g,r,n,b,t,z,l⟩ := c
  have u : g ∘ ringShift p s = lockB := funext fun j =>
    (congrFun b (s+j)).symm.trans ((orbit_mem.mp a).2.1 j)
  obtain ⟨γ,w⟩ := h.record r u
  have v : β = γ := by
    by_contra y
    have m : changeBit β i = γ := by
      apply changeBit_only y
      intro j q
      exact sideHue_inj _ _ _ ((orbit_at a j).symm.trans ((t j q).trans (orbit_at w j)))
    apply d i
    rw [m,← h.mass s,Int.natCast_pos]
    exact Finset.card_pos.mpr ⟨_,w⟩
  subst γ
  exact ⟨g,w,n,z,l⟩
end Frontier

end Xinghan.Plane
