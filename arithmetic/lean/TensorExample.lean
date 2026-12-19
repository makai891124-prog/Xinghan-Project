import Mathlib

namespace Xinghan.TensorExample

abbrev Table := Matrix (Fin 3) (Fin 3) ℝ

/-- Row-major marks 0 through 7, with a variable last mark. -/
def mark (t : ℝ) (i j : Fin 3) : ℝ :=
  if i.val = 2 ∧ j.val = 2 then t else (↑(3*i.val+j.val : ℕ) : ℝ)

/-- Each direction supplies the mass and first moment of every line. -/
def read (t : ℝ) (u : Table) (i : Fin 3) (k : Fin 2) : ℝ × ℝ :=
  (∑ j, u i j * mark t i j ^ k.val, ∑ j, u j i * mark t j i ^ k.val)

def Blind (t : ℝ) (u : Table) : Prop := ∀ i k, read t u i k = (0,0)

def sign : Fin 3 → ℝ := ![1,-2,1]

/-- The rank-one outer product of the two signed second differences. -/
def tensor : Table := Matrix.vecMulVec sign sign

/-- Neither the regular example t=8 nor the altered example t=9 merges two marks. -/
theorem noCollisions {t : ℝ} (ht : 7 < t) :
    Function.Injective (fun z : Fin 3 × Fin 3 => mark t z.1 z.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  have small (a b : Fin 3) (hn : ¬(a.val=2 ∧ b.val=2)) :
      (↑(3*a.val+b.val : ℕ) : ℝ) < t := by
    have hl : 3*a.val+b.val ≤ 7 := by omega
    exact lt_of_le_of_lt (by exact_mod_cast hl) ht
  change mark t i j = mark t i' j' at h
  unfold mark at h
  split_ifs at h with h1 h2 h3
  · apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega
  · exact ((small i' j' h2).ne h.symm).elim
  · exact ((small i j h1).ne h).elim
  · have he : 3*i.val+j.val = 3*i'.val+j'.val := by exact_mod_cast h
    apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

/-- The full kernel for arbitrary real marks, even if some marks coincide. -/
theorem exactKernel (t : ℝ) (u : Table) :
    Blind t u ↔ ∃ a : ℝ, u = a • tensor ∧ a*(t-8) = 0 := by
  constructor
  · intro h
    have e00 := h 0 0
    have e01 := h 0 1
    have e10 := h 1 0
    have e11 := h 1 1
    have e20 := h 2 0
    norm_num [read,mark,Fin.sum_univ_three] at e00 e01 e10 e11 e20
    obtain ⟨r0,c0⟩ := e00
    obtain ⟨s0,d0⟩ := e01
    obtain ⟨r1,c1⟩ := e10
    obtain ⟨s1,d1⟩ := e11
    obtain ⟨r2,c2⟩ := e20
    have he : u = u 0 0 • tensor := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [tensor,sign,Matrix.vecMulVec_apply] <;> linarith
    refine ⟨u 0 0,he,?_⟩
    have hlast := h 2 1
    rw [he] at hlast
    have hr := congrArg Prod.fst hlast
    norm_num [read,mark,tensor,sign,Matrix.vecMulVec_apply,Fin.sum_univ_three] at hr
    linarith only [hr]
  · rintro ⟨a,rfl,ha⟩ i k
    apply Prod.ext <;> fin_cases i <;> fin_cases k <;>
      norm_num [read,mark,tensor,sign,Matrix.vecMulVec_apply,Fin.sum_univ_three] <;>
      linarith only [ha]

theorem equalReadings (t : ℝ) (u v : Table) :
    read t u = read t v ↔ ∃ a : ℝ, u-v = a • tensor ∧ a*(t-8) = 0 := by
  rw [← exactKernel]
  have sub (i : Fin 3) (k : Fin 2) :
      read t (u-v) i k = read t u i k - read t v i k := by
    apply Prod.ext <;> simp [read,sub_mul,Finset.sum_sub_distrib]
  constructor
  · intro h i k
    rw [sub,h,sub_self]
    rfl
  · intro h
    funext i k
    apply sub_eq_zero.mp
    rw [← sub]
    exact h i k

def Law (u : Table) : Prop := (∀ i j, 0 < u i j) ∧ (∑ i, ∑ j, u i j) = 1

noncomputable def uniform : Table := Matrix.of fun _ _ => 1/9

noncomputable def shifted : Table := uniform + (1/27 : ℝ) • tensor

theorem twoLaws : Law uniform ∧ Law shifted ∧ shifted ≠ uniform := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i j
    norm_num [uniform]
  · norm_num [uniform,Fin.sum_univ_three]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shifted,uniform,tensor,sign,Matrix.vecMulVec_apply]
  · norm_num [shifted,uniform,tensor,sign,Matrix.vecMulVec_apply,Fin.sum_univ_three]
  · intro he
    have h := congrArg (fun a : Table => a 0 0) he
    norm_num [shifted,uniform,tensor,sign,Matrix.vecMulVec_apply] at h

theorem observable_ne {t : ℝ} (ht : t ≠ 8) : Function.Injective (read t) := by
  intro u v h
  obtain ⟨a,ha,he⟩ := (equalReadings t u v).mp h
  have hz := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ht)
  exact sub_eq_zero.mp (by rw [ha,hz,zero_smul])

/-- Only the two last first moments change, by a known amount.
Here k=0 is mass, k=1 is the arithmetic first moment. -/
theorem response (t : ℝ) (i : Fin 3) (k : Fin 2) :
    read t shifted i k - read t uniform i k =
      if i = 2 ∧ k = 1 then ((t-8)/27,(t-8)/27) else (0,0) := by
  apply Prod.ext <;> fin_cases i <;> fin_cases k <;>
    norm_num [read,shifted,uniform,mark,tensor,sign,Matrix.vecMulVec_apply,Fin.sum_univ_three] <;>
    ring

/-- With the stated squared-distance convention for all 12 readings,
the response along this probability perturbation vanishes quadratically. -/
theorem squaredResponse (t : ℝ) :
    (∑ i, ∑ k, let e := read t shifted i k - read t uniform i k
      e.1^2 + e.2^2) = 2*((t-8)/27)^2 := by
  simp only [response]
  norm_num [Fin.sum_univ_three,Fin.sum_univ_two]
  ring

/-- The witness consists of two strictly positive normalized distributions. -/
theorem ambiguity_iff (t : ℝ) :
    (∃ u v, Law u ∧ Law v ∧ u ≠ v ∧ read t u = read t v) ↔ t = 8 := by
  constructor
  · rintro ⟨u,v,_,_,hne,he⟩
    by_contra ht
    exact hne (observable_ne ht he)
  · rintro rfl
    obtain ⟨h1,h2,h3⟩ := twoLaws
    refine ⟨shifted,uniform,h2,h1,h3,(equalReadings _ _ _).mpr ⟨1/27,?_,by ring⟩⟩
    simp [shifted]

theorem blindNonzero_iff (t : ℝ) :
    (∃ u : Table, u ≠ 0 ∧ Blind t u) ↔ t = 8 := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨a,rfl,he⟩ := (exactKernel t u).mp h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (fun hz => hu (by rw [hz,zero_smul])))
  · rintro rfl
    refine ⟨tensor,?_,(exactKernel _ _).mpr ⟨1,(one_smul _ _).symm,by ring⟩⟩
    intro hz
    have hh := congrArg (fun a : Table => a 0 0) hz
    norm_num [tensor,sign,Matrix.vecMulVec_apply] at hh

end Xinghan.TensorExample
