import SeamWords

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

/-! A rung consists of two trivalent vertices sharing one edge. Old colours
    u,v are inside. New colours a,b are outside. The middle edge must have
    colour p.c u + p.c a = p.c v + p.c b, which must be nonzero. -/

def wires (a b u v : D) : Prop :=
  p.c a + p.c u = p.c b + p.c v ∧ p.c a + p.c u ≠ 0

lemma wires_iff (a b u v : D) :
    p.wires a b u v ↔ (a = b ∧ u = v ∧ u ≠ a) ∨ (a ≠ b ∧ u = b ∧ v = a) := by
  simp only [wires, ne_eq, p.add_zero_iff, p.injective.eq_iff]
  constructor
  · rintro ⟨h,hne⟩
    by_cases he : a = b
    · subst b
      exact Or.inl ⟨rfl,p.injective (add_left_cancel h), Ne.symm hne⟩
    right
    have hv : b ≠ v := by
      intro h'
      subst v
      exact hne (p.injective ((p.add_zero_iff _ _).mp (h.trans (p.twice (p.c b)))))
    have hau : a ≠ v → b ≠ u → False := by
      intro ha hb
      have huv : u ≠ v := by
        intro e
        subst v
        exact he (p.injective (add_right_cancel h))
      have ht := Finset.card_le_univ ({a,b,u,v} : Finset D)
      simp [Finset.card_insert_of_notMem, he,hne,ha,hb,hv,huv,D] at ht
    by_cases e : b = u
    · subst u
      rw [add_comm (p.c a)] at h
      exact ⟨he,rfl,(p.injective (add_left_cancel h)).symm⟩
    · have e' : a = v := Classical.byContradiction fun h => hau h e
      subst v
      rw [add_comm (p.c b)] at h
      exact ⟨he,p.injective (add_left_cancel h),rfl⟩
  · rintro (⟨rfl,rfl,h⟩|⟨h,rfl,rfl⟩)
    · exact ⟨rfl, Ne.symm h⟩
    · exact ⟨add_comm _ _,h⟩

lemma wire_charge {a b u v : D} (h : p.wires a b u v) :
    p.c u + p.c v = p.c a + p.c b := by
  rcases (p.wires_iff _ _ _ _).mp h with ⟨rfl,rfl,_⟩|⟨_,rfl,rfl⟩
  · rw [p.twice,p.twice]
  · exact add_comm _ _

lemma wire_middle (a b u v : D) :
    p.wires a b u v ↔ ∃! i, p.c a + p.c u + p.c i = 0 ∧
      p.c b + p.c v + p.c i = 0 := by
  simp only [p.add_zero_iff]
  constructor
  · rintro ⟨he,hn⟩
    obtain ⟨i,hi⟩ := p.onto _ hn
    exact ⟨i,⟨hi.symm,he.symm.trans hi.symm⟩,fun _ h => p.injective (h.1.symm.trans hi.symm)⟩
  · rintro ⟨i,⟨ha,hb⟩,_⟩
    exact ⟨ha.trans hb.symm, by rw [ha]; exact p.nz _⟩

open Classical in
def rung (f : D → D → K) (a b : D) : K :=
  ∑ u, ∑ v, if p.wires a b u v then f u v else 0

lemma rung_ne (f : D → D → K) {a b : D} (h : a ≠ b) :
    p.rung f a b = f b a := by
  classical
  simp [rung, wires_iff, h, ite_and]

lemma rung_eq (f : D → D → K) (a : D) :
    p.rung f a a = f a a + ∑ u, f u u := by
  classical
  have h (u : D) :
      (∑ v, if p.wires a a u v then f u v else 0) = if u=a then 0 else f u u := by
    by_cases he : u=a <;> simp [wires_iff,he]
  have hh (u : D) : (if u=a then 0 else f u u) =
      (if u=a then f u u else 0) + f u u := by split <;> simp [p.twice]
  simp only [rung,h,hh,Finset.sum_add_distrib]
  simp

def dotted (f : D → D → K) (a b : D) : K :=
  p.c a ^ 2 * p.rung (fun u v => p.c u * f u v) a b

lemma dotted_ne (f : D → D → K) {a b : D} (h : a ≠ b) :
    p.dotted f a b = p.c a ^ 2 * (p.c b * f b a) := by rw [dotted,p.rung_ne _ h]

lemma dotted_eq (f : D → D → K) (a : D) :
    p.dotted f a a = f a a + p.c a ^ 2 * ∑ u, p.c u * f u u := by
  rw [dotted,p.rung_eq]
  rw [mul_add,← mul_assoc,← pow_succ,p.cube,one_mul]

end Palette
end Xinghan.Boundary
