import RimProbeEvenSizes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

def loopSlice (E : Finset (V × V)) (x : V → Bool) (n : ℕ) :=
  (fixedRows E x).filter (fun w => shadeCount E w = n)

def loopMass (E : Finset (V × V)) (t n : ℕ) :=
  ∑ x ∈ shadeSet E t, (loopSlice E x n).card

variable {i j : ℕ}

lemma loopSlice.flip (h : maximalBits E t x) (k : i+j = 2*t)
    (p : y ∈ loopSlice E x i) : shadeMix y x ∈ loopSlice E x j := by
  obtain ⟨q,r⟩ := Finset.mem_filter.mp p
  have f := fixedRows.size h q
  exact Finset.mem_filter.mpr ⟨fixedRows.paired q,by omega⟩

theorem loopMass.symm (E : Finset (V × V)) (k : i+j = 2*t) :
    loopMass E t i = loopMass E t j := by
  refine Finset.sum_congr rfl ?_
  intro x r
  obtain p := shadeSet.mem.mp r
  refine Finset.card_bij (fun w _ => shadeMix w x)
    (fun _ q => loopSlice.flip p k q) (fun _ _ _ _ q => (shadeMix.cancel _ _ _).mp q)
    (fun w q => ⟨_,loopSlice.flip p ((Nat.add_comm j i).trans k) q,shadeMix.double x w⟩)

end Frontier

end Xinghan.Plane
