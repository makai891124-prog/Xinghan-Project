import RimProbeClockGuard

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

lemma guarded.shift (r : guarded T (ringShift p s) (afterJoint (ringShift q s)) x f i c₀) :
    guarded T p (afterJoint q) x f (s+i) c₀ := by
  obtain ⟨g,d,v,a,b,c,e⟩ := r
  refine ⟨g,d,v,a,funext fun j => ?_,fun j m => ?_,e⟩
  · simpa only [comp_apply,ringShift,show s+(j-s) = j by simp] using congrFun b (j-s)
  have u : j-s ≠ i := fun v => m (by rw [← v];simp)
  simpa only [afterJoint,ringShift,← add_assoc,show s+(j-s)=j by simp] using c (j-s) u

lemma guarded.rename (r : guarded T p y x f i c₀) (σ : Hue ≃ Hue)
    (a : ∀ f ∈ T, σ ∘ f ∈ T) :
    guarded T p y x (σ ∘ f) i (σ c₀) := by
  obtain ⟨g,d,v,w,b,c,e⟩ := r
  exact ⟨σ ∘ g,a _ d,fun u => v (funext fun j => σ.injective (congrFun u j)),
    congrArg σ w,funext fun j => congrArg σ (congrFun b j),fun j m => congrArg σ (c j m),
    fun j => by simpa only [comp_apply,Equiv.apply_eq_iff_eq] using e j⟩

variable [Fintype V]

theorem FullFan.guard_pair (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y)) :
    (∃ i, i ≠ 0 ∧ guarded (holes R x) p (afterJoint q) x f i q3) ∨
    (∃ i, i ≠ 0 ∧ guarded (holes R x) p (afterJoint q) x g i q2) := by
  rcases h.cross_choice z u r s t v with e|e|e|e
  · exact .inl ⟨4,by decide,h.guard_site z k u s (by decide) e (by unfold shield Two;decide) (by decide) (by decide)⟩
  · exact .inl ⟨3,by decide,h.guard_site z k u s (by decide) e (by unfold shield Two;decide) (by decide) (by decide)⟩
  · exact .inr ⟨2,by decide,h.guard_site z k r t (by decide) e (by unfold shield Two;decide) (by decide) (by decide)⟩
  exact .inr ⟨1,by decide,h.guard_site z k r t (by decide) e (by unfold shield Two;decide) (by decide) (by decide)⟩

end Frontier

end Xinghan.Plane
