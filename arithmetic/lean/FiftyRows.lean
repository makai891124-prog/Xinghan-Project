import EvenFaces
import SplitGate
namespace Xinghan.Fifty
open Finset Parity Mixed
open EvenFaces (triangle Data)
variable {N x y z t : ℕ} {w : ℕ →₀ ℚ}

def observe (f : Pattern → ℚ) (x y z t : ℕ) : Fin 9 → ℚ :=
  ![f {x},f {y},f {z},f {t},f {x,y},f {x,y,z},f {x,z,t},f {x,y,t},f {y,z,t}]

def coeff : Fin 9 → ℚ := ![1,1,1,1,-2,1,-1,1,-1]

theorem cancel (hw : allowed N w) (hzt : N < (z*t)^2) (hne : z ≠ t) :
    readout w {z,t} = readout w {z} + readout w {t} - 1 := by
  have ha : Voltage.apart N {z} {t} := by simp [Voltage.apart,hne,hzt]
  simpa using Voltage.split_eval hw ha

theorem signed (hw : allowed N w) (d : Data N x y z t) (hzt : N < (z*t)^2) :
    ∑ i, coeff i * observe (readout w) x y z t i = 2 := by
  have a := triangle hw d.xy d.xz d.yz d.xyz
  have b := triangle hw d.xz d.xt d.zt d.xzt
  have c := triangle hw d.xy d.xt d.yt d.xyt
  have e := triangle hw d.yz d.yt d.zt d.yzt
  have p := cancel hw hzt d.zt
  norm_num [Fin.sum_univ_succ,coeff,observe]
  linarith only [a,b,c,e,p]

def mult : Fin 9 → ℕ := ![5,5,5,5,10,5,5,5,5]
def extremum : Fin 9 → ℚ := ![1,1,1,1,-1,1,-1,1,-1]

theorem size : ∑ i, mult i = 50 := by norm_num [Fin.sum_univ_succ,mult]

theorem scalar (i : Fin 9) (r : ℚ) :
    2 * coeff i * r - (mult i:ℚ)/25 ≤ (mult i:ℚ) * r^2 := by
  have h : (mult i:ℚ) * extremum i = 5*coeff i ∧ (extremum i)^2 = 1 := by
    fin_cases i <;> norm_num [mult,extremum,coeff]
  have he := mul_nonneg (Nat.cast_nonneg (α := ℚ) (mult i)) (sq_nonneg (5*r-extremum i))
  linarith only [he,congrArg (fun a => a*r) h.1,congrArg (fun a => (mult i:ℚ)*a) h.2]

theorem weighted {N x y z t : ℕ} {w : ℕ →₀ ℚ}
    (hw : allowed N w) (d : Data N x y z t) (hzt : N < (z*t)^2) :
    2 ≤ ∑ i, (mult i:ℚ) * (observe (readout w) x y z t i)^2 := by
  let r := observe (readout w) x y z t
  have h := sum_le_sum (s := univ) (fun i _ => scalar i (r i))
  have hs : ∑ i, coeff i * r i = 2 := signed hw d hzt
  simp only [sum_sub_distrib,mul_assoc,← mul_sum,hs,← sum_div,← Nat.cast_sum,size] at h
  norm_num at h
  exact h

def face (x y z t : ℕ) : Fin 9 → Pattern :=
  ![{x},{y},{z},{t},{x,y},{x,y,z},{x,z,t},{x,y,t},{y,z,t}]

theorem in_face (f : Pattern → ℚ) (x y z t : ℕ) (i : Fin 9) :
    f (face x y z t i) = observe f x y z t i := by
  fin_cases i <;> rfl

theorem real_rows {N j x y z t : ℕ} (d : Data N x y z t) (hzt : N < (z*t)^2)
    (rows : Fin 9 → Finset ℕ)
    (sub : ∀ i, rows i ⊆ activeRows N j)
    (counts : ∀ i, (rows i).card = mult i)
    (labels : ∀ i, ∀ p ∈ rows i, lab N p = face x y z t i)
    (disj : Set.PairwiseDisjoint (univ : Finset (Fin 9)) rows) :
    ∃ I ⊆ activeRows N j, I.card = 50 ∧ ∀ w, allowed N w → 2 ≤ energy N I w := by
  refine ⟨univ.biUnion rows, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact sub i hi
  · rw [card_biUnion disj]
    simp only [counts,size]
  · intro w hw
    apply le_trans (weighted hw d hzt)
    change _ ≤ ∑ p ∈ univ.biUnion rows, (residual N w p)^2
    rw [sum_biUnion disj]
    apply sum_le_sum
    intro i _
    have h (p : ℕ) (hp : p ∈ rows i) :
        residual N w p ^ 2 = observe (readout w) x y z t i ^ 2 := by
      rw [raw_value (sub i hp) hw, labels i p hp, in_face (readout w)]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,counts]

end Xinghan.Fifty
