import RimProbeFieldMany

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


variable {I : Type} {F : I → Polynomial K} {D : Finset I} {n : ℕ}
variable {H : Hue → Polynomial K}

omit [IsDomain K] in
lemma poly_sum_bound (t : ∀ i ∈ D, (F i).natDegree ≤ n) :
    (∑ i ∈ D, F i).natDegree ≤ n := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i S m ih =>
    rw [Finset.sum_insert m]
    exact (natDegree_add_le _ _).trans (max_le (t _ (Finset.mem_insert_self _ _))
      (ih fun j u => t _ (Finset.mem_insert_of_mem u)))

omit [IsDomain K] in
lemma poly_product_bound (D : Finset I) (F : I → Polynomial K) :
    (∏ i ∈ D, F i).natDegree ≤ ∑ i ∈ D, (F i).natDegree := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i S m ih =>
    rw [Finset.prod_insert m,Finset.sum_insert m]
    exact natDegree_mul_le.trans (Nat.add_le_add_left ih _)

omit [IsDomain K] in
lemma poly_product_small (t : ∀ i ∈ D, (F i).natDegree ≤ 1) :
    (∏ i ∈ D, F i).natDegree ≤ D.card := by
  have l := Finset.sum_le_sum t
  simpa using (poly_product_bound D F).trans l

lemma poly_product_linear (t : ∀ i ∈ D, (F i).natDegree = 1) :
    (∏ i ∈ D, F i) ≠ 0 ∧ (∏ i ∈ D, F i).natDegree = D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i S m ih =>
    obtain ⟨a,b⟩ := ih (fun j u => t _ (Finset.mem_insert_of_mem u))
    have r := t _ (Finset.mem_insert_self i S)
    have w : F i ≠ 0 := fun j => by simp [j] at r
    rw [Finset.prod_insert m,Finset.card_insert_of_notMem m,natDegree_mul w a,r,b]
    exact ⟨mul_ne_zero w a,Nat.add_comm _ _⟩
end Frontier

end Xinghan.Plane
