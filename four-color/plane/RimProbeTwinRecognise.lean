import RimProbeTwinOne

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable [Fintype V]

open Canopy

theorem FullFan.present (h : FullFan R x p) (z : CriticalNet R S) (u : f ∈ holes R x) :
    ∃ s : Fin 5, ∃ σ : Equiv.Perm Hue, f ∘ ringShift p s = σ ∘ lockB := by
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total z.simple).mpr z.failure))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  exact full_pattern ((h.as_cap z).rim.good (rim_rows.mp u)) (((h.as_cap z).sealed d).full _ u)

theorem FullFan.recognise (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ l, JointAt p R x l (q l))
    (m : (friends R S (p (i+1))).card = 6) (n : (holes R x).card < 2880)
    (u : f ∈ holes R x) (w : g ∈ holes R x) (e : f ∘ p = g ∘ p)
    (b : f x = g x) (a : f (afterJoint q i) = g (afterJoint q i))
    (d : f (afterJoint q (i+1)) = g (afterJoint q (i+1))) : f = g := by
  have l := h.joint_views z.toCriticalNet k
  obtain ⟨s,σ,t⟩ := h.present z.toCriticalNet u
  have U (j : V → Hue) (v : j ∈ holes R x) (y : f ∘ p = j ∘ p) :
      σ.symm ∘ j ∈ labelsOn (holes R x) p s := by
    refine Finset.mem_filter.mpr ⟨(l.sealed s).rename _ _ v,funext fun r => ?_⟩
    have c : j (p (s+r)) = σ (lockB r) := (congrFun y (s+r)).symm.trans (congrFun t r)
    exact (congrArg σ.symm c).trans (σ.symm_apply_apply _)
  have v := h.twin_locked z k m n (U _ u rfl) (U _ w e) (congrArg σ.symm b)
    (congrArg σ.symm a) (congrArg σ.symm d)
  exact funext fun j => σ.symm.injective (congrFun v j)

end Frontier

end Xinghan.Plane
