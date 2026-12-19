import ReuseLimit

namespace Xinghan.Marker
open Finset Parity
abbrev Form := (Pattern → ℚ) →ₗ[ℚ] ℚ

def shifted (B : Pattern) (t : ℕ) : Form where
  toFun f := (-1:ℚ)^B.card * ∑ X ∈ B.powerset, (-1:ℚ)^X.card * f (insert t X)
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm c]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun X _ => mul_left_comm _ c _

theorem shifted_apply (B : Pattern) (t : ℕ) (f : Pattern → ℚ) :
    shifted B t f = (-1:ℚ)^B.card * ∑ X ∈ B.powerset, (-1:ℚ)^X.card * f (insert t X) := rfl

/-- The marker acts by erasure on inclusion tests. -/
theorem erase_test (B C : Pattern) (t : ℕ) :
    shifted B t (pulse C) = if C.erase t = B then 1 else 0 := by
  have hi (X : Pattern) : C ⊆ insert t X ↔ C.erase t ⊆ X := by
    refine ⟨fun h p hp => (mem_insert.mp (h (mem_erase.mp hp).2)).resolve_left
      (mem_erase.mp hp).1, fun h p hp => ?_⟩
    by_cases e : p = t
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert.mpr (Or.inr (h (mem_erase.mpr ⟨e,hp⟩)))
  have eq : (∑ X ∈ B.powerset, (-1:ℚ)^X.card * pulse C (insert t X)) =
      obs B.powerset (wave B) (C.erase t) := by
    rw [obs,sum_filter]
    refine sum_congr rfl fun X hx => ?_
    simp [pulse,hi,wave,mem_powerset.mp hx]
  rw [shifted_apply,eq,delta B B _ (Subset.refl _)]
  split_ifs with h
  · rw [h]
    rcases neg_one_pow_eq_or (R:=ℚ) B.card with u|u <;> rw [u] <;> norm_num
  · exact mul_zero _

theorem atom (B C : Pattern) (t : ℕ) (ht : t ∉ B) (hc : C ≠ insert t B) :
    shifted B t (pulse C) = if C = B then 1 else 0 := by
  rw [erase_test]
  have hh : C.erase t = B ↔ C = B := by
    constructor
    · intro h
      by_cases f : t ∈ C
      · exact (hc (by rw [← h,insert_erase f])).elim
      · rwa [erase_eq_of_notMem f] at h
    · rintro rfl; exact erase_eq_of_notMem ht
  simp only [hh]

theorem zero_mass (B : Pattern) (t : ℕ) (hb : B.Nonempty) :
    shifted B t 1 = 0 := by
  have h : (1 : Pattern → ℚ) = pulse ∅ := by ext; simp [pulse]
  rw [h,erase_test]
  simp [Ne.symm hb.ne_empty]

structure Design where
  base : Pattern
  sets : Finset Pattern
  mark : Pattern → ℕ

def Fits (D : Design) (G : Finset Pattern) : Prop :=
  (∀ C ∈ G, C.Nonempty ∧ (C ∈ D.sets ↔ C ⊆ D.base ∧ 2 ≤ C.card)) ∧
  (∀ B ∈ D.sets, B.Nonempty ∧ D.mark B ∉ B ∧ insert (D.mark B) B ∉ G)

def contrast (D : Design) : Form :=
  LinearMap.proj D.base - (∑ q ∈ D.base, LinearMap.proj ({q} : Pattern)) -
    ∑ B ∈ D.sets, shifted B (D.mark B)

theorem contrast_apply (D : Design) (f : Pattern → ℚ) :
    contrast D f = f D.base - (∑ q ∈ D.base, f {q}) -
      ∑ B ∈ D.sets, shifted B (D.mark B) f := by
  simp only [contrast,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.proj_apply]

theorem kills (D : Design) (G : Finset Pattern) (h : Fits D G) (C : Pattern) (hc : C ∈ G) :
    contrast D (pulse C) = 0 := by
  have k : (∑ B ∈ D.sets, shifted B (D.mark B) (pulse C)) = if C ∈ D.sets then 1 else 0 := by
    calc
      _ = ∑ B ∈ D.sets, if C = B then (1:ℚ) else 0 := by
        refine sum_congr rfl fun B hB => atom B C _ (h.2 B hB).2.1 ?_
        exact fun e => (h.2 B hB).2.2 (e ▸ hc)
      _ = _ := by rw [sum_ite_eq]
  rw [contrast_apply,k]
  simp only [(h.1 C hc).2]
  by_cases hs : 2 ≤ C.card
  · have z : (∑ q ∈ D.base, pulse C {q}) = 0 := by
      refine sum_eq_zero fun q _ => ite_eq_right ?_
      intro incl
      have := card_le_card incl
      rw [card_singleton] at this
      omega
    rw [z]
    simp [pulse,hs]
  · have hc1 := card_pos.mpr (h.1 C hc).1
    obtain ⟨q,rfl⟩ := card_eq_one.mp (show C.card = 1 by omega)
    simp [pulse,sum_ite_eq]

theorem constant (D : Design) (G : Finset Pattern) (h : Fits D G) :
    contrast D 1 = 1 - D.base.card := by
  have hz : (∑ B ∈ D.sets, shifted B (D.mark B) 1) = 0 :=
    sum_eq_zero fun B hB => zero_mass B _ (h.2 B hB).1
  rw [contrast_apply,hz]
  simp

def response (G : Finset Pattern) (c : Pattern → ℚ) : Pattern → ℚ :=
  1 - ∑ C ∈ G, c C • pulse C

theorem constant_response (D : Design) (G : Finset Pattern) (h : Fits D G) (c : Pattern → ℚ) :
    contrast D (response G c) = 1 - D.base.card := by
  rw [response,map_sub,map_sum,constant D G h]
  have hz : (∑ C ∈ G, (contrast D) (c C • pulse C)) = 0 := by
    exact sum_eq_zero fun C hc => by rw [map_smul,kills D G h C hc,smul_zero]
  rw [hz,sub_zero]

end Xinghan.Marker
