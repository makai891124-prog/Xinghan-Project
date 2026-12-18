import RealProbeParity
import FreePathCosts

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}


theorem count_unit : count 1 = 1 := by
  rw [← Int.ofNat_inj, count_exact, show det 1 = 1 by decide]
  decide

theorem count_power (A : Op) (n : ℕ) : count (A^n) = count A ^ n := by
  induction n with
  | zero => simp [count_unit]
  | succ n ih => rw [pow_succ,count_comp,ih,pow_succ]

theorem count_injective (ha : 0 < count A) : Function.Injective A := by
  apply det_inj
  intro h
  have he := count_exact A
  rw [h,abs_zero] at he
  omega

theorem commute_apply (e : Commute A B) (x : Site) : A (B x) = B (A x) :=
  DFunLike.congr_fun e.eq x

def Cop (A B : Op) := A.range ⊔ B.range = ⊤

theorem solve (h : Cop A B) (x : Site) :
    ∃ y z : Site, A y + B z = x := by
  have hx : x ∈ A.range ⊔ B.range := by rw [show A.range ⊔ B.range = ⊤ from h]; trivial
  obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,hy⟩ := AddSubgroup.mem_sup.mp hx
  exact ⟨y,z,hy⟩

theorem cop_of_solve (h : ∀ x : Site, ∃ y z : Site, A y + B z = x) : Cop A B := by
  apply top_unique
  intro x _
  obtain ⟨y,z,rfl⟩ := h x
  exact AddSubgroup.mem_sup.mpr ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,rfl⟩

theorem cop_symm (h : Cop A B) : Cop B A := by
  unfold Cop at *
  rw [sup_comm,h]

theorem cop_pow (e : Commute A B) (h : Cop A B) (n : ℕ) : Cop (A^n) B := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact cop_of_solve (fun x => ⟨x,0, by simp⟩)
  | succ n ih =>
    rw [pow_succ']
    apply cop_of_solve
    intro x
    obtain ⟨u,v,rfl⟩ := solve h x
    obtain ⟨y,z,rfl⟩ := solve ih u
    refine ⟨y,A z+v,?_⟩
    change A ((A^n) y) + B (A z+v) = _
    rw [map_add,map_add,commute_apply e,add_assoc]

theorem cop_powers (e : Commute A B) (h : Cop A B) (i j : ℕ) : Cop (A^i) (B^j) :=
  cop_symm (cop_pow (e.pow_left i).symm (cop_symm (cop_pow e h i)) j)

theorem prod_le (A B : Op) : (A * B).range ≤ A.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨B x,rfl⟩

theorem power_le (A : Op) {k n : ℕ} (h : k ≤ n) : (A^n).range ≤ (A^k).range := by
  rw [← Nat.add_sub_of_le h, pow_add]
  exact prod_le _ _

theorem cop_inf (ha : 0 < count A) (hb : 0 < count B)
    (e : Commute A B) (h : Cop A B) : (A*B).range = A.range ⊓ B.range := by
  have le : (A*B).range ≤ A.range ⊓ B.range :=
    le_inf (prod_le A B) (by rw [e.eq]; exact prod_le B A)
  apply le_antisymm le
  apply AddSubgroup.relIndex_eq_one.mp
  have m := AddSubgroup.relIndex_mul_index le
  have t := Eighth.joint_index A.range B.range
  rw [show A.range ⊔ B.range = ⊤ from h, AddSubgroup.index_top, mul_one] at t
  rw [t] at m
  change _ * (count A * count B) = count (A*B) at m
  rw [count_comp] at m
  exact mul_right_cancel₀ (Nat.mul_pos ha hb).ne' (m.trans (one_mul _).symm)

theorem crt (h : Cop A B) (x y : Site) :
    ∃ z, x - z ∈ A.range ∧ y - z ∈ B.range := by
  obtain ⟨u,v,hu⟩ := solve h (x-y)
  refine ⟨x - A u,⟨u,by abel⟩,⟨-v,?_⟩⟩
  change B (-v) = y - (x - A u)
  rw [map_neg]
  have hh : B v = x-y-A u := by rw [←hu]; abel
  rw [hh]
  abel

/-- A library has enough addresses exactly when it can list all residue classes. -/
theorem cover_iff (ha : 0 < count A) (K : ℕ) :
    (∃ f : Fin K → Site, ∀ x, ∃ i, x - f i ∈ A.range) ↔ count A ≤ K := by
  let : Finite (Site ⧸ A.range) := Nat.finite_of_card_ne_zero ha.ne'
  have hh := Eighth.early_library A.range A.range K
  simp only [and_self,inf_idem] at hh
  exact hh

end Ninth.Library
