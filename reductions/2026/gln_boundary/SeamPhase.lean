import SeamGraph

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
Use the six terms of a trivalent alternating tensor. A digit 0,1,2
represents signed height -1,0,1. The exponent is h+2 modulo 3.
These are local algebraic terms, independent of the input diagram.
-/

abbrev Phase := D × Bool

def heights (q : Phase) : Word 3 :=
  match q with
  | (0,false) => ![0,2,1]
  | (0,true)  => ![2,0,1]
  | (1,false) => ![1,0,2]
  | (1,true)  => ![1,2,0]
  | (2,false) => ![2,1,0]
  | (2,true)  => ![0,1,2]

lemma phase_total (q : Phase) : cost (heights q) = 3 := by
  rcases q with ⟨i,b⟩
  fin_cases i <;> cases b <;> rfl

lemma phase_bijective (q : Phase) : Function.Injective (heights q) := by
  have h : ∀ q : Phase, ∀ i j, heights q i = heights q j → i = j := by decide
  exact fun _ _ e => h q _ _ e

variable {n m : ℕ}

def Side.readHeight (s : Side n m) (t : Fin s.vertices → Phase)
    (slot : Fin n ⊕ (Fin m × Bool)) : D :=
  let a := s.incidence.symm slot
  heights (t a.1) a.2

def Side.rim (s : Side n m) (t : Fin s.vertices → Phase) : Word n :=
  fun i => s.readHeight t (.inl i)

def Side.ends (s : Side n m) (t : Fin s.vertices → Phase) (b : Bool) : Word m :=
  fun e => s.readHeight t (.inr (e,b))

lemma incidence_count (s : Side n m) : 3*s.vertices = n + 2*m := by
  have h := Fintype.card_congr s.incidence
  simpa [Fintype.card_prod,Fintype.card_sum,D,mul_comm] using h

lemma total_height (s : Side n m) (t : Fin s.vertices → Phase) :
    cost (s.rim t) + (cost (s.ends t true) + cost (s.ends t false)) = n + 2*m := by
  have he := Equiv.sum_comp s.incidence.symm
    (fun v => (heights (t v.1) v.2).val)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have h : ∀ v, (∑ i, (heights (t v) i).val) = 3 := fun v => phase_total _
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,h,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at he
  exact he.trans (by rw [mul_comm,incidence_count])

namespace Palette
variable {K : Type} [Field K] (p : Palette K)
open Classical

lemma vertex_alternating (x : Word 3) :
    (if Function.Injective x then (1 : K) else 0) =
      p.unequal (x 0) (x 1) + p.unequal (x 1) (x 2) + p.unequal (x 2) (x 0) := by
  by_cases e : x 0 = x 1
  · have hn : ¬Function.Injective x := fun h => (by decide : (0:D) ≠ 1) (h e)
    have eq : p.unequal (x 2) (x 1) = p.unequal (x 1) (x 2) := by
      simp only [p.unequal_bit,bit]
      by_cases h : x 1 = x 2
      · simp [h]
      · simp [h,Ne.symm h]
    rw [ite_eq_right hn,e,p.unequal_self,zero_add,eq,p.twice]
  by_cases e' : x 1 = x 2
  · have hn : ¬Function.Injective x := fun h => (by decide : (1:D) ≠ 2) (h e')
    rw [ite_eq_right hn,← e',p.unequal_one e,p.unequal_one (Ne.symm e),
        p.unequal_self,add_zero,p.twice]
  by_cases e'' : x 2 = x 0
  · have hn : ¬Function.Injective x := fun h => (by decide : (2:D) ≠ 0) (h e'')
    rw [ite_eq_right hn,p.unequal_one e,p.unequal_one e',e'',p.unequal_self,p.twice,add_zero]
  have hi : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (e h).elim
      | exact (e' h).elim
      | exact (e'' h).elim
      | exact (e h.symm).elim
      | exact (e' h.symm).elim
      | exact (e'' h.symm).elim
  rw [ite_eq_left hi,p.unequal_one e,p.unequal_one e',p.unequal_one e'',p.twice,zero_add]

def amplitude (q : Phase) (x : Word 3) : K :=
  ∏ i, p.c (x i) ^ ((heights q i).val+2)

lemma vertex_transform (x : Word 3) :
    (if Function.Injective x then (1 : K) else 0) = ∑ q, p.amplitude q x := by
  have pow4 (i : D) : p.c i ^ 4 = p.c i := by
    rw [show (4:ℕ)=3+1 from rfl,pow_succ,p.cube,one_mul]
  rw [p.vertex_alternating]
  norm_num [amplitude, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
    Fin.prod_univ_three,heights,pow4,p.cube,D,unequal]
  ring

theorem global_transform (s : Side n m) (x : Word n) (y : Word m) :
    (if s.Proper x y then (1 : K) else 0) =
      ∑ t : Fin s.vertices → Phase, ∏ v, p.amplitude (t v) (s.atSlot x y v) := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin s.vertices => Phase)
    (fun v q => p.amplitude q (s.atSlot x y v))]
  simp only [← p.vertex_transform,Finset.prod_boole,Finset.mem_univ,true_implies,Side.Proper]
  split
  next hx => exact ite_eq_left hx
  next hx => exact ite_eq_right hx

end Palette
end Xinghan.Boundary
