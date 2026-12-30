import RimProbeDialEnd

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

variable [Fintype V]

lemma FullFan.reset_label (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ k, JointAt p R x k (q k))
    (d : f ∈ orbitRows (holes R x) p (afterJoint q) s β) (c : Hue) :
    resetAt f x c ∈ orbitRows (holes R x) p (afterJoint q) s β := by
  obtain ⟨a,b,e⟩ := orbit_mem.mp d
  apply orbit_mem.mpr
  refine ⟨rim_rows.mpr ?_,fun i => ?_,fun i => ?_⟩
  · intro i j k
    simpa only [resetAt,ite_eq_right k.1,ite_eq_right k.2.1] using (rim_rows.mp a) k
  · have w : p (s+i) ≠ x := (z.simple.diff _ _ (h.spoke _)).symm
    simpa only [resetAt,ite_eq_right w] using b i
  have w : afterJoint q (s+i) ≠ x := (g _).2
  simpa only [resetAt,ite_eq_right w] using e i

theorem FullFan.no_unique_label (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) :
    viewMass (holes R x) p (afterJoint q) β ≠ 4 := by
  intro d
  have a : (orbitRows (holes R x) p (afterJoint q) 0 β).Nonempty := by
    rw [← Finset.card_pos,← Int.natCast_pos]
    exact (show (0:ℤ)<4 by decide).trans_eq d.symm
  obtain ⟨f,u⟩ := a
  obtain ⟨g,r,n⟩ := h.two_witnesses z k u
  have s := h.reset_label z.toCriticalNet k r (f x)
  have t := h.single_same z.toCriticalNet k d u s (by simp [resetAt])
  apply n
  intro v e
  have b : f v = g v := by simpa only [resetAt,ite_eq_right e] using congrFun t v
  rw [b]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem FullFan.at_least_twice (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) :
    let m := viewMass (holes R x) p (afterJoint q) β
    m = 0 ∨ 8 ≤ m := by
  have e := h.even_labels z.toCriticalNet k
  have a := e.1 β
  have b := e.2.1 β
  have d := h.no_unique_label z k (β:=β)
  dsimp only
  omega

end Frontier

end Xinghan.Plane
