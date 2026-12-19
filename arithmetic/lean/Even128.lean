import EvenFaces
namespace Xinghan.EvenFaces
open Finset Parity Mixed

def mult : Fin 11 → ℕ := ![24,8,8,8,16,16,16,8,8,8,8]
def extremum : Fin 11 → ℚ := ![1,1,1,1,-1,-1,-1,1,1,1,-1]

theorem size : ∑ i, mult i = 128 := by norm_num [Fin.sum_univ_succ,mult]

theorem scalar (i : Fin 11) (r : ℚ) :
    2 * coeff i * r - (mult i:ℚ)/64 ≤ (mult i:ℚ) * r^2 := by
  have h : (mult i:ℚ) * extremum i = 8*coeff i ∧ (extremum i)^2 = 1 := by
    fin_cases i <;> norm_num [mult,extremum,coeff]
  have he := mul_nonneg (Nat.cast_nonneg (α := ℚ) (mult i)) (sq_nonneg (8*r-extremum i))
  linarith only [he,congrArg (fun a => a*r) h.1,congrArg (fun a => (mult i:ℚ)*a) h.2]

theorem weighted {N x y z t : ℕ} {w : ℕ →₀ ℚ}
    (hw : allowed N w) (d : Data N x y z t) :
    2 ≤ ∑ i, (mult i:ℚ) * (observe (readout w) x y z t i)^2 := by
  let r := observe (readout w) x y z t
  have h := sum_le_sum (s := univ) (fun i _ => scalar i (r i))
  have hs : ∑ i, coeff i * r i = 2 := signed hw d
  simp only [sum_sub_distrib,mul_assoc,← mul_sum,hs,← sum_div,← Nat.cast_sum,size] at h
  norm_num at h
  exact h

def face (x y z t : ℕ) : Fin 11 → Pattern :=
  ![{x},{y},{z},{t},{x,y},{x,z},{x,t},{x,y,z},{x,z,t},{x,y,t},{y,z,t}]

theorem in_face (f : Pattern → ℚ) (x y z t : ℕ) (i : Fin 11) :
    f (face x y z t i) = observe f x y z t i := by
  fin_cases i <;> rfl

theorem real_rows {N j x y z t : ℕ} (d : Data N x y z t)
    (rows : Fin 11 → Finset ℕ)
    (sub : ∀ i, rows i ⊆ activeRows N j)
    (counts : ∀ i, (rows i).card = mult i)
    (labels : ∀ i, ∀ p ∈ rows i, lab N p = face x y z t i)
    (disj : Set.PairwiseDisjoint (univ : Finset (Fin 11)) rows) :
    ∃ I ⊆ activeRows N j, I.card = 128 ∧ ∀ w, allowed N w → 2 ≤ energy N I w := by
  refine ⟨univ.biUnion rows, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact sub i hi
  · rw [card_biUnion disj]
    simp only [counts,size]
  · intro w hw
    apply le_trans (weighted hw d)
    change _ ≤ ∑ p ∈ univ.biUnion rows, (residual N w p)^2
    rw [sum_biUnion disj]
    apply sum_le_sum
    intro i _
    have h (p : ℕ) (hp : p ∈ rows i) :
        residual N w p ^ 2 = observe (readout w) x y z t i ^ 2 := by
      rw [raw_value (sub i hp) hw, labels i p hp, in_face (readout w)]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,counts]

theorem within_protocol (v : Fin 11 → ℕ) (h : ∑ i, v i < 128) :
    ∑ i, (v i:ℚ)*(extremum i / 8)^2 < 2 := by
  have eq (i : Fin 11) : (extremum i / 8)^2 = 1/64 := by
    fin_cases i <;> norm_num [extremum]
  simp only [eq,← sum_mul,← Nat.cast_sum]
  have hh : ((∑ i, v i:ℕ):ℚ) < 128 := by exact_mod_cast h
  linarith

end Xinghan.EvenFaces
