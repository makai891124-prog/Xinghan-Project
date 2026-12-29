import SeamWings
import SeamCurrent

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
variable (u v : D → K)

/-! Sum four of the ports and leave the last colour exposed. -/

def halfJoin (a b c d e : D) : K :=
  if p.balanced5 a b c d e then wing u v a b c d e else 0

lemma join_halves (a b c d e : D) :
    p.joined u v a b c d e =
      p.halfJoin u v a b c d e + p.halfJoin v u b a e d c := by
  simp only [p.joined_value,halfJoin,← p.balanced_swap a b c d e]
  split <;> simp

lemma half_drop (d e : D) :
    (∑ a, ∑ b, ∑ c, p.halfJoin u v a b c d e) = (∑ x, u x) * (v d + v e) := by
  by_cases h : d = e
  · simp [halfJoin,wing,h,p.twice]
  have hn : p.c d + p.c e ≠ 0 :=
    fun hz => h (p.injective ((p.add_zero_iff _ _).mp hz))
  obtain ⟨t,ht⟩ := p.onto _ hn
  have uniq (a : D) : p.balanced5 a e e d e ↔ a = t := by
    unfold balanced5
    rw [add_assoc (p.c a) (p.c e),p.twice,add_zero,add_assoc,p.add_zero_iff,← ht]
    exact p.injective.eq_iff
  have hsel (a b c : D) : p.halfJoin u v a b c d e =
      if c = e then if b = e then if a = t then (∑ x,u x) * (v d + v e) else 0 else 0 else 0 := by
    by_cases hc : c = e
    · subst c
      by_cases hb : b = e
      · subst b
        simp [halfJoin,wing,uniq]
      · simp [halfJoin,wing,hb]
    · simp [halfJoin,wing,hc]
  simp [hsel]

lemma mirror_drop (d e : D) :
    (∑ a, ∑ b, ∑ c, p.halfJoin v u b a e d c) = (∑ x, v x) * (u d + u e) := by
  have perm (a b c : D) : p.halfJoin v u b a e d c = p.halfJoin v u b a c d e := by
    by_cases he : c = e
    · subst c
      rfl
    · simp [halfJoin,wing,he,Ne.symm he]
  simp_rw [perm]
  rw [Finset.sum_comm]
  exact p.half_drop v u d e

def residual (e : D) : K :=
  ∑ d, ∑ a, ∑ b, ∑ c, p.joined u v a b c d e

theorem residual_value (e : D) :
    p.residual u v e = (∑ i, u i) * v e + (∑ i, v i) * u e := by
  simp only [residual,p.join_halves,Finset.sum_add_distrib,p.half_drop,p.mirror_drop]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  have hs (x : K) : (∑ _ : D, x) = x := by rw [Fin.sum_univ_three,p.twice,zero_add]
  rw [hs,hs]
  linear_combination (∑ i, u i) * (∑ i, v i) * p.two

def echo (m n r : ℕ) : K :=
  ∑ e, p.residual (fun i => p.c i ^ m) (fun i => p.c i ^ n) e * p.c e ^ r

theorem echo_value (m n r : ℕ) :
    p.echo m n r =
      (if m % 3 = 0 then 1 else 0) * (if (n+r) % 3 = 0 then 1 else 0) +
      (if n % 3 = 0 then 1 else 0) * (if (m+r) % 3 = 0 then 1 else 0) := by
  simp only [echo,p.residual_value,add_mul,mul_assoc,← pow_add,Finset.sum_add_distrib,
    ← Finset.mul_sum,p.all_powers]

theorem stagger_exit : p.echo 0 1 2 = 1 ∧ p.echo 1 0 2 = 1 := by
  norm_num [p.echo_value]

end Palette
end Xinghan.Boundary
