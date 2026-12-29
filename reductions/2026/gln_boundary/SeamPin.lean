import SeamOperators

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)


/-! Local filtering on coordinates that determine a word on the support.
    A forbidden third value saves one power. -/
open Classical

def fixColour (f : Table K n) (i : Fin n) (a : D) : Table K n :=
  fun u => if u i = a then f u else 0

lemma twice_gate (a b : D) :
    (if a = b then 1 else 0 : K) = 1 + p.c a^2 * p.c b + p.c a * p.c b^2 := by
  rw [← p.gate_value]
  have h1 := p.cube a
  have h2 := p.cube b
  linear_combination h1 + h2 + (1 + p.c a ^ 2 * p.c b + p.c a * p.c b ^ 2) * p.two

lemma two_cost (f : Table K n) (i : Fin n) (a : D) (d : Word n)
    (hne : p.moment (fixColour f i a) d ≠ 0) :
    p.moment f d ≠ 0 ∨ p.moment f (bump d i) ≠ 0 ∨
      p.moment f (bump (bump d i) i) ≠ 0 := by
  by_contra! h
  apply hne
  calc
    _ = p.moment f d + p.c a^2 * p.moment f (bump d i) +
          p.c a * p.moment f (bump (bump d i) i) := by
      simp only [moment,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [show fixColour f i a u = (if a = u i then 1 else 0 : K) * f u by
        by_cases e : a = u i <;> simp [fixColour,e,eq_comm],
        p.twice_gate,p.mark_bump,p.mark_bump,p.mark_bump]
      ring
    _ = 0 := by simp [h.1,h.2.1,h.2.2]

def SmallAt (f : Table K n) (i : Fin n) := ∃ b, ∀ u, f u ≠ 0 → u i ≠ b

lemma one_cost {f : Table K n} {i : Fin n} (hs : SmallAt f i) (a : D)
    (d : Word n) (hne : p.moment (fixColour f i a) d ≠ 0) :
    p.moment f d ≠ 0 ∨ p.moment f (bump d i) ≠ 0 := by
  obtain ⟨b,hb⟩ := hs
  have hab : a ≠ b := by
    rintro rfl
    apply hne
    apply Finset.sum_eq_zero
    intro u _
    by_cases h : f u = 0
    · simp [fixColour,h]
    · simp [fixColour,hb _ h]
  obtain ⟨c,hc⟩ := p.onto (p.c a + p.c b)
    (fun h => hab (p.injective ((p.add_zero_iff _ _).mp h)))
  have hca : c ≠ a := by
    intro h
    rw [h] at hc
    exact p.nz b (add_left_cancel (hc.symm.trans (add_zero _).symm))
  have hcb : c ≠ b := by
    intro h
    rw [h,add_comm] at hc
    exact p.nz a (add_left_cancel (hc.symm.trans (add_zero _).symm))
  have hall (u : Word n) (hu : f u ≠ 0) : u i = a ∨ u i = c := by
    have h : u i ≠ b := hb u hu
    have := (u i).isLt
    unfold D at *
    omega
  have eq : (p.c a + p.c c) * p.moment (fixColour f i a) d =
      p.moment f (bump d i) + p.c c * p.moment f d := by
    simp only [moment,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [p.mark_bump]
    by_cases h : f u = 0
    · simp [fixColour,h]
    rcases hall u h with h|h
    · simp only [fixColour,h,↓reduceIte]
      ring
    · simp only [fixColour,h,ite_eq_right hca,zero_mul,mul_zero]
      rw [mul_left_comm,p.twice]
  by_contra! hn
  rw [hn.1,hn.2,mul_zero,add_zero] at eq
  exact hca (p.injective ((p.add_zero_iff _ _).mp
    ((mul_eq_zero.mp eq).resolve_right hne))).symm

end Palette
end Xinghan.Boundary
