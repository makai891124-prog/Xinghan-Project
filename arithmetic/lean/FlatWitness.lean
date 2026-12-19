import ReuseFloor
namespace Xinghan.Parity
open Finset

def capOK (N j b : ℕ) : Prop :=
  ∃ a : ℕ → ℤ, (∀ p ∈ activeRows N j, |a p| ≤ (b:ℤ)) ∧
    (∀ B ∈ cheap N (activeRows N j),
      (∑ p ∈ (activeRows N j).filter (fun p => B ⊆ lab N p), a p) = 0) ∧
    0 < ∑ p ∈ activeRows N j, (a p)^2 ∧
    2 * (∑ p ∈ activeRows N j, (a p)^2) ≤ (∑ p ∈ activeRows N j, a p)^2

theorem cap_energy {N j b : ℕ} (hn : 0 < N) (hc : capOK N j b) :
    ∀ w, allowed N w → 2 ≤ energy N (activeRows N j) w := by
  obtain ⟨a,_,h⟩ := hc
  exact (complete N j hn).mp ((integer_iff N j hn).mp ⟨a,h⟩)

def countIn (N : ℕ) (D : Finset ℕ) (B : Pattern) :=
  (D.filter fun p => B ⊆ lab N p).card

def allocation (N j b : ℕ) (D : Finset ℕ) : Prop :=
  ∃ F ⊆ activeRows N j, Disjoint D F ∧ F.card = 2*D.card*b ∧
    ∀ B ∈ cheap N (activeRows N j), countIn N F B = b * countIn N D B

theorem take_part (R D : Finset ℕ) (h : D ⊆ R) (v : ℤ) :
    (∑ p ∈ R, if p ∈ D then v else (0:ℤ)) = D.card * v := by
  rw [← sum_filter,show R.filter (fun p => p ∈ D) = D by
    ext p; exact mem_filter.trans ⟨fun a => a.2,fun hp => ⟨h hp,hp⟩⟩,sum_const,nsmul_eq_mul]

theorem flat_witness {N j b : ℕ} {D : Finset ℕ} (hd : D ⊆ activeRows N j)
    (hpos : 0 < D.card) (hb : 0 < b) (h : allocation N j b D)
    (hcost : 2*b+4 ≤ D.card*b) : capOK N j b := by
  let R := activeRows N j
  obtain ⟨F,hf,hdis,hsize,hbal⟩ := h
  let a := fun p => (if p ∈ D then (b:ℤ) else 0) - (if p ∈ F then (1:ℤ) else 0)
  have hsq (p : ℕ) : (a p)^2 = (if p ∈ D then (b:ℤ)^2 else 0) +
      (if p ∈ F then (1:ℤ) else 0) := by
    by_cases e : p ∈ D
    · simp [a,e,disjoint_left.mp hdis e]
    · by_cases u : p ∈ F <;> simp [a,e,u]
  have e : (∑ p ∈ R, (a p)^2) = ((D.card*b^2+2*D.card*b:ℕ):ℤ) := by
    simp_rw [hsq]
    rw [sum_add_distrib,take_part R D hd,take_part R F hf,hsize]
    push_cast
    ring
  have u : (∑ p ∈ R, a p) = -((D.card*b:ℕ):ℤ) := by
    unfold a
    rw [sum_sub_distrib,take_part R D hd,take_part R F hf,hsize]
    push_cast
    ring
  refine ⟨a,fun p _ => ?_,fun B hB => ?_,?_,?_⟩
  · unfold a
    rw [abs_le]
    split_ifs <;> omega
  · let P := fun p => B ⊆ lab N p
    have eq (Z : Finset ℕ) (hZ : Z ⊆ R) (v : ℤ) :
        (∑ p ∈ R.filter P, if p ∈ Z then v else 0) = (countIn N Z B:ℤ)*v := by
      rw [← sum_filter,show (R.filter P).filter (fun p => p ∈ Z) = Z.filter P by
        ext p
        simp only [mem_filter]
        exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨hZ a.1,a.2⟩,a.1⟩⟩,sum_const,nsmul_eq_mul]
      rfl
    unfold a
    rw [sum_sub_distrib,eq D hd,eq F hf,hbal B hB]
    push_cast
    ring
  · rw [e]
    positivity
  · rw [e,u,neg_sq]
    exact_mod_cast (flat_iff D.card b hpos hb).mpr hcost

/-- In this class of windows, microscopic use caps are exactly determined
by the number of exceptional rows. The allocation only needs to exist when
the scalar inequality is satisfied. -/
theorem exact_cap {N j b : ℕ} (hn : 0 < N) (hb : 0 < b)
    (w : ℕ →₀ ℚ) (hw : allowed N w)
    (P : ℕ → Prop) [DecidablePred P] (hr : ∀ p ∈ activeRows N j,
        residual N w p = if P p then -1 else 0)
    (hs : 2*b+4 ≤ ((activeRows N j).filter P).card*b →
      allocation N j b ((activeRows N j).filter P)) :
    capOK N j b ↔ 2*b+4 ≤ ((activeRows N j).filter P).card*b := by
  constructor
  · rintro ⟨a,hc,ha,hp,he⟩
    exact reuse_floor _ P a b (forced_sum hn a ha w hw P hr)
      (fun p hx => hc p (mem_filter.mp hx).1) hp he
  · intro c
    exact flat_witness (filter_subset _ _) (Nat.pos_of_mul_pos_right (by omega : 0 <
      ((activeRows N j).filter P).card*b)) hb (hs c) c

end Xinghan.Parity
