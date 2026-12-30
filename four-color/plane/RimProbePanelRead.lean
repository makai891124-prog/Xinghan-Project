import RimProbePanelSwap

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

def switchTwo (β : Fin 5 → Bool) :=
  fun i => if i = 1 ∨ i = 2 then !(β i) else β i

lemma switch_twice (β : Fin 5 → Bool) : switchTwo (switchTwo β) = β := by
  funext i
  unfold switchTwo
  split <;> simp

lemma side_two (i : Fin 5) (β : Fin 5 → Bool)
    (r : i = 0 ∨ i = 3 → sideHue i (β i) = q0 ∨ sideHue i (β i) = q2) :
    exchange13 (sideHue i (β i)) = sideHue i (switchTwo β i) := by
  exact (by decide : ∀ i : Fin 5, ∀ b : Bool,
    (i = 0 ∨ i = 3 → sideHue i b = q0 ∨ sideHue i b = q2) → exchange13 (sideHue i b) =
    sideHue i (if i = 1 ∨ i = 2 then !b else b)) i (β i) r

lemma outChange_rim (s : f ∘ p = lockB) : outChange p f ∘ p = lockB := by
  funext i
  by_cases d : keepEnds p (p i)
  · simpa only [comp_apply,outChange,ite_eq_left d] using congrFun s i
  have a : i ≠ 0 := fun e => d (.inl (congrArg p e))
  have b : i ≠ 4 := fun e => d (.inr (congrArg p e))
  have y : f (p i) = lockB i := congrFun s i
  rw [comp_apply,outChange,ite_eq_right d,y]
  exact (by decide : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 → exchange13 (lockB i) = lockB i) i a b

variable [Fintype V]

theorem FullFan.outChange_read (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ orbitRows (holes R x) p (afterJoint q) 0 β)
    (w : only02 R x p f) :
    outChange p f ∈ orbitRows (holes R x) p (afterJoint q) 0 (switchTwo β) := by
  obtain ⟨a,b,c⟩ := orbit_mem.mp u
  simp only [zero_add] at b c
  apply orbit_mem.mpr
  simp only [zero_add]
  refine ⟨w.proper z.simple a,fun i => congrFun (outChange_rim (funext b)) i,fun i => ?_⟩
  have d : ¬keepEnds p (afterJoint q i) := by
    intro r
    apply (k (i+1)).far h z
    apply petal_mem.mpr
    right
    rcases r with e|e
    · exact ⟨0,e.symm⟩
    exact ⟨4,e.symm⟩
  rw [outChange,ite_eq_right d,c]
  apply side_two
  intro e
  rw [← c i]
  rcases e with rfl|rfl
  · exact w _ _ (.inl rfl) d ⟨(z.simple.diff _ _ (h.spoke 0)).symm,(k 1).2,(k 1).1.1⟩
  exact w _ _ (.inr rfl) d ⟨(z.simple.diff _ _ (h.spoke 4)).symm,(k 4).2,(k 4).1.2⟩
end Frontier

end Xinghan.Plane
