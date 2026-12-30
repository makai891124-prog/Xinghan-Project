import RimProbeCrossAvoid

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

lemma joint_shift (k : ∀ j, JointAt p R x j (q j)) (s i : Fin 5) :
    JointAt (ringShift p s) R x i (ringShift q s i) := by
  unfold JointAt ringShift
  rw [← add_sub_assoc]
  exact k _

lemma oneAway.shift (r : oneAway T (ringShift p s) (afterJoint (ringShift q s)) x f i) :
    oneAway T p (afterJoint q) x f (s+i) := by
  obtain ⟨g,d,v,a,b,c⟩ := r
  refine ⟨g,d,v,a,funext fun j => ?_,fun j m => ?_⟩
  · simpa only [comp_apply,ringShift,show s+(j-s) = j by simp] using congrFun b (j-s)
  have e : j-s ≠ i := fun v => m (by rw [← v];simp)
  simpa only [afterJoint,ringShift,← add_assoc,show s+(j-s)=j by simp] using c (j-s) e

lemma oneAway.rename (r : oneAway T p y x f i) (σ : Hue ≃ Hue)
    (a : ∀ f ∈ T, σ ∘ f ∈ T) :
    oneAway T p y x (σ ∘ f) i := by
  obtain ⟨g,d,v,w,b,c⟩ := r
  refine ⟨σ ∘ g,a _ d,fun u => v (funext fun j => σ.injective (congrFun u j)),
    congrArg σ w,funext fun j => congrArg σ (congrFun b j),fun j e => congrArg σ (c j e)⟩

lemma step_bit : ∀ (i : Fin 5) (b : Bool) (c : Hue),
    c ≠ stepWord (2+i) → c ≠ stepWord (2+i+1) →
    keepsLast (sideHue (2+i) b) c → backName c = sideHue i (!b) := by
  unfold keepsLast
  decide

end Frontier

end Xinghan.Plane
