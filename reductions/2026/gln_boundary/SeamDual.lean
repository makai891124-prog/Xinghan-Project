import SeamWords

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

lemma power_sum (m : ℕ) (h : 0 < m) (hm : m ≤ 5) :
    (∑ i, p.c i ^ m) = if m=3 then 1 else 0 := by
  have e1 : (∑ i, p.c i ^ 1) = 0 := by simpa only [pow_one] using p.sum_c
  have e3 : (∑ i, p.c i ^ 3) = 1 := by
    simp only [p.cube, Fin.sum_univ_three, p.twice, zero_add]
  have hstep (q : ℕ) : (∑ i, p.c i ^ (3+q)) = ∑ i, p.c i ^ q := by
    simp only [pow_add, p.cube, one_mul]
  rcases (show m=1 ∨ m=2 ∨ m=3 ∨ m=3+1 ∨ m=3+2 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact e1
  · exact p.sum_c_sq
  · exact e3
  · rw [hstep]; exact e1
  · rw [hstep]; exact p.sum_c_sq

lemma atom_pair (a b : D) :
    (∑ i, p.c i * p.c i ^ a.val * p.c i ^ b.rev.val) = if a=b then 1 else 0 := by
  have eq (i : D) : p.c i * p.c i ^ a.val * p.c i ^ b.rev.val =
      p.c i ^ (1+a.val+b.rev.val) := by rw [pow_add, pow_add, pow_one]
  simp only [eq]
  have ha : a.val < 3 := a.isLt
  have hb : b.val < 3 := b.isLt
  have h' : b.rev.val = 3-(b.val+1) := Fin.val_rev _
  have he : 1+a.val+b.rev.val=3 ↔ a=b := by rw [Fin.ext_iff]; omega
  rw [p.power_sum _ (by omega) (by omega)]
  simp only [he]

lemma orthogonal (a b : Word n) :
    (∑ x : Word n, p.twist x * p.mark a x * p.mark (turn b) x) = if a=b then 1 else 0 := by
  simp only [twist, mark, turn, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => D)
    (fun j i => p.c i * p.c i ^ (a j).val * p.c i ^ (b j).rev.val)]
  simp only [p.atom_pair, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff]

lemma orthogonal_points (x y : Word n) :
    (∑ d : Word n, p.twist x * p.mark (turn d) x * p.mark d y) = if x=y then 1 else 0 := by
  let M : Matrix (Word n) (Word n) K := Matrix.of p.mark
  let N : Matrix (Word n) (Word n) K := Matrix.of fun u b => p.twist u * p.mark (turn b) u
  have hMN : M * N = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.one_apply, M, N, Matrix.of_apply]
    rw [← p.orthogonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  exact (show (N * M) x y = _ by rw [hNM, Matrix.one_apply])

lemma invert (f : Table K n) (x : Word n) :
    p.twist x * p.eval (fun d => p.moment f (turn d)) x = f x := by
  have eq : p.twist x * p.eval (fun d => p.moment f (turn d)) x =
      ∑ y, f y * (∑ d, p.twist x * p.mark d x * p.mark (turn d) y) := by
    simp only [eval, moment, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have ec (y : Word n) : (∑ d, p.twist x * p.mark d x * p.mark (turn d) y) =
      if x=y then 1 else 0 := by
    rw [← p.orthogonal_points]
    let e : Word n ≃ Word n := ⟨turn,turn,turn_turn,turn_turn⟩
    exact Fintype.sum_equiv e _ _ fun d => by simp [e]
  rw [eq]
  simp [ec]

lemma extract (f : Table K n) (b : Word n) :
    p.moment (fun x => p.twist x * p.eval f x) (turn b) = f b := by
  have eq : p.moment (fun x => p.twist x * p.eval f x) (turn b) =
      ∑ a, f a * (∑ x, p.twist x * p.mark a x * p.mark (turn b) x) := by
    simp only [moment, eval, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp [p.orthogonal]

lemma all_zero (f : Table K n) (h : ∀ d, p.moment f d = 0) : ∀ x, f x = 0 := by
  intro x
  rw [← p.invert f x]
  simp [eval,h]

end Palette
end Xinghan.Boundary
