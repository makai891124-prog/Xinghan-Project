import Fee
import Mathlib.Tactic.Linarith

open scoped ComplexConjugate
open Filter Topology
noncomputable section
namespace Fourth

def evolve (v : ℂ) (d : List ℂ → ℝ) : ℕ → List ℂ → ℝ
  | 0, xs => d xs
  | n+1, xs => evolve v d n (xs.map (v * ·)) + evolve v d n (xs.map (conj v * ·))

def price (v : ℂ) (d : List ℂ → ℝ) (n : ℕ) (xs : List ℂ) : ℝ :=
  evolve v d n xs / evolve v d n [1,0]

variable {X Y : Type} {d : List X → ℝ}

theorem IsFee.pull (hd : IsFee d) (t : Y → X) : IsFee (fun l => d (l.map t)) := by
  induction hd with
  | atom q =>
    have he : (fun l => cut q (l.map t)) = cut (q ∘ t) := by
      funext l
      simp [cut, List.mem_map]
    rw [he]
    exact .atom _
  | zero => exact .zero
  | add _ _ h k => exact .add h k
  | scale r hr _ h => exact .scale r hr h
  | lim _ ht h => exact .lim h (fun l => ht (l.map t))

theorem IsFee.nn (hd : IsFee d) (l : List X) : 0 ≤ d l := by
  induction hd with
  | atom q => unfold cut; split <;> norm_num
  | zero => exact le_rfl
  | add _ _ h k => exact add_nonneg h k
  | scale _ hr _ h => exact mul_nonneg hr h
  | lim _ ht h => exact ge_of_tendsto' (ht l) h

theorem IsFee.diag (hd : IsFee d) (x : X) : d [x,x] = 0 := by
  induction hd with
  | atom q => simp [cut]
  | zero => rfl
  | add _ _ h k => simp [h,k]
  | scale _ _ _ h => simp [h]
  | lim _ ht h =>
    exact tendsto_nhds_unique (ht [x,x]) (by simp_rw [h]; exact tendsto_const_nhds)

theorem IsFee.sym (hd : IsFee d) (x y : X) : d [x,y] = d [y,x] := by
  induction hd with
  | atom q => simp [cut, or_comm]
  | zero => rfl
  | add _ _ h k => simp only [h,k]
  | scale _ _ _ h => simp only [h]
  | lim _ ht h =>
    exact tendsto_nhds_unique (ht [x,y]) (by simp_rw [h]; exact ht [y,x])

theorem IsFee.tri (hd : IsFee d) (x y z : X) : d [x,z] ≤ d [x,y] + d [y,z] := by
  induction hd with
  | atom q =>
    cases hx : q x <;> cases hy : q y <;> cases hz : q z <;> norm_num [cut,hx,hy,hz]
  | zero => simp
  | add _ _ h k => linarith
  | scale r hr _ h => rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hr
  | lim _ ht h => exact le_of_tendsto_of_tendsto' (ht [x,z]) ((ht [x,y]).add (ht [y,z])) h

theorem IsFee.evol {f : List ℂ → ℝ} (hd : IsFee f) (v : ℂ) (n : ℕ) :
    IsFee (evolve v f n) := by
  induction n with
  | zero => exact hd
  | succ n ih => exact .add (ih.pull (v * ·)) (ih.pull (conj v * ·))

theorem IsFee.priced {f : List ℂ → ℝ} (hd : IsFee f) (v : ℂ) (n : ℕ) :
    IsFee (price v f n) := by
  have hn := hd.evol v n
  unfold price
  simp_rw [div_eq_inv_mul]
  exact .scale _ (inv_nonneg.mpr (hn.nn [1,0])) hn

end Fourth
