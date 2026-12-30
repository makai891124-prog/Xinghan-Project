import RimProbeGaugeKeep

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

theorem FullFan.short_outer (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (u : f ∈ holes R x) (a : g ∈ holes R x) (e : f ∘ p = g ∘ p)
    (w : ∀ l, l ≠ i → l ≠ i+1 → f (afterJoint q l) = g (afterJoint q l)) :
    ∀ l, f (afterJoint q l) = g (afterJoint q l) := by
  have y := h.joint_views z.toCriticalNet k
  obtain ⟨s,σ,b⟩ := h.present z.toCriticalNet u
  have d : (σ.symm ∘ f) ∘ ringShift p s = lockB := funext fun j =>
    (congrArg σ.symm (congrFun b j)).trans (σ.symm_apply_apply _)
  obtain ⟨β,r⟩ := y.record ((y.sealed s).rename σ.symm _ u) d
  have v := h.keep_outer z k t m r ((y.sealed s).rename σ.symm _ a)
    (funext fun j => congrArg σ.symm (congrFun e j)) (i:=i)
    (fun j x y => congrArg σ.symm (w j x y))
  exact fun j => σ.symm.injective (v j)

theorem FullFan.screen (h : FullFan R x p) (z : CriticalNet R S)
    (u : f ∈ holes R x) (n : l ≠ r₀) :
    ∃ i : Fin 5, ∀ j, j ≠ i → j ≠ i+1 →
      Two (f ∘ p) l r₀ j ∨ Two (f ∘ p) l r₀ (j+1) := by
  obtain ⟨s,σ,b⟩ := h.present z u
  obtain ⟨i,d⟩ := shield_two (σ.symm l) (σ.symm r₀) (fun m => n (σ.symm.injective m))
  have y (j) (e : Two lockB (σ.symm l) (σ.symm r₀) j) : Two (f ∘ p) l r₀ (s+j) := by
    have v : (f ∘ p) (s+j) = σ (lockB j) := congrFun b j
    unfold Two
    rw [v]
    rcases e with a|a <;> simp [a]
  refine ⟨s+i,fun j a c => ?_⟩
  have d₁ : j-s ≠ i := fun e => a (by rw [← e];simp)
  have d₂ : j-s ≠ i+1 := fun e => c (by rw [add_assoc,← e];simp)
  rcases d _ d₁ d₂ with e|e
  · left
    simpa only [show s+(j-s)=j by simp] using y _ e
  right
  simpa only [← add_assoc,show s+(j-s)=j by simp] using y _ e
end Frontier

end Xinghan.Plane
