import RimProbeMixedBlocks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {D : (I → Hue) → Prop} {price : (I → Hue) → ℤ}
variable {U : Finset I} {q : Hue}

omit [LinearOrder I] in
lemma select_class (e : Equivalence P) (i : I) :
    Finset.univ.filter (P i) ∈ selections P := by
  apply in_selections.mpr
  intro j k p h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,e.trans (Finset.mem_filter.mp h).2 p⟩

theorem BlockOrbit.locked (h : BlockOrbit b P D w) (g : ∀ t, D t → t i ≠ t j)
    (a : lane b (w i) = lane b (w j)) : P i j := by
  by_contra k
  have n := g _ h.start
  have v := flipped_partner a n.symm
  have r := g _ (h.kept _ (select_class h.disk.eqv i))
  apply r
  simp only [untilAt,Finset.mem_filter,Finset.mem_univ,true_and,h.disk.eqv.refl i,k,
    ite_true,ite_false,v]

def onlyOn (H : I → I → Prop) (w : I → Hue) : Prop :=
  ∀ ⦃i j⦄, H i j → w i ≠ w j

theorem rigid_iff (e : DiskOrder P) (g : ∀ ⦃i j⦄, P i j → lane b (w i) = lane b (w j))
    (H : I → I → Prop) :
    BlockOrbit b P (onlyOn H) w ↔ onlyOn H w ∧
      ∀ ⦃i j⦄, H i j → lane b (w i) = lane b (w j) → P i j := by
  constructor
  · exact fun h => ⟨h.start,fun _ _ v a => h.locked (fun _ r => r v) a⟩
  rintro ⟨k,l⟩
  refine ⟨e,g,?_⟩
  intro U m i j d same
  have t := congrArg (lane b) same
  have p : lane b (w i) = lane b (w j) := by
    change (lane b ∘ untilAt b (· ∈ U) w) i = (lane b ∘ untilAt b (· ∈ U) w) j at t
    rwa [keeper] at t
  have s := l d p
  have z := in_selections.mp m
  have q : i ∈ U ↔ j ∈ U := ⟨fun h => z s h,fun h => z (e.eqv.symm s) h⟩
  apply k d
  by_cases r : i ∈ U
  · have y := congrArg (invert b) same
    simpa only [untilAt,ite_eq_left r,ite_eq_left (q.mp r),invert_twice] using y
  simpa only [untilAt,ite_eq_right r,ite_eq_right (mt q.mpr r)] using same

end Frontier

end Xinghan.Plane
