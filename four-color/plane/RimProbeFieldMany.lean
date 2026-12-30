import RimProbeFieldApart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


variable {I : Type} {F : I → Polynomial K} {D : Finset I}

lemma apartOver.product (h : ∀ i ∈ D, apartOver (F i) a) :
    apartOver (∏ i ∈ D, F i) a := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact unitL _
  | @insert i S m ih =>
    rw [Finset.prod_insert m]
    exact (h _ (Finset.mem_insert_self _ _)).pair
      (ih fun j v => h _ (Finset.mem_insert_of_mem v))

lemma dividesOver.product (h : ∀ i ∈ D, dividesOver (F i) d)
    (t : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → apartOver (F i) (F j)) :
    dividesOver (∏ i ∈ D, F i) d := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨1,one_ne_zero,one_dvd _⟩
  | @insert i S m ih =>
    rw [Finset.prod_insert m]
    have s : S ⊆ insert i S := Finset.subset_insert _ _
    have r : i ∈ insert i S := Finset.mem_insert_self _ _
    have y := ih (fun j a => h _ (s a)) (fun j a k b => t _ (s a) _ (s b))
    have w (j) (v : j ∈ S) : apartOver (F j) (F i) :=
      t _ (s v) _ r (fun g => m (g ▸ v))
    exact dividesOver.multiply (apartOver.product w).flip (h _ r) y

lemma dividesOver.bound (t : dividesOver a d) (h : d ≠ 0) :
    a.natDegree ≤ d.natDegree := by
  obtain ⟨x,k,w⟩ := t
  have e := C_ne_zero.mpr k
  have v := natDegree_le_of_dvd w (mul_ne_zero e h)
  simpa only [natDegree_mul e h,natDegree_C,zero_add] using v
end Frontier

end Xinghan.Plane
