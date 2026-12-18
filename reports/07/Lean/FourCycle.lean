import TurnLaw

/-!
A single exact four-periodic orbit suffices in rank two.
The operator is only assumed additive, not invertible or length preserving.
-/

open Fourth Sixth.Response
namespace Seventh.Turn

theorem det_one_square (T : Op) : det (1+T^2) = (1-det T)^2 + (tr T)^2 := by
  have h (x : Site) : (1+T^2 : Op) x = x + (tr T • T x - det T • x) := by
    rw [cayley]
    rfl
  unfold det
  rw [h,h]
  simp [tr,det]
  ring

/-- Noninjectivity of the observable sum of the input and its second iterate. -/
theorem collision_iff (T : Op) :
    T^2 = -1 ↔ ¬Function.Injective (1+T^2 : Op) := by
  constructor
  · intro h hinj
    rw [h,add_neg_cancel] at hinj
    exact (by decide : ((1,0) : Site) ≠ 0) (hinj rfl)
  · intro hn
    have he : det (1+T^2) = 0 := by
      by_contra h
      exact hn (det_inj h)
    rw [det_one_square] at he
    have hd : det T = 1 := by nlinarith [sq_nonneg (tr T)]
    have ht : tr T = 0 := by nlinarith [sq_nonneg (1-det T)]
    rw [cayley,hd,ht,one_zsmul,zero_zsmul,zero_sub]

/-- A single nonzero site changing to its inverse in two steps. -/
theorem antipode_iff (T : Op) :
    T^2 = -1 ↔ ∃ w : Site, w ≠ 0 ∧ (T^2 : Op) w = -w := by
  constructor
  · intro h
    exact ⟨(1,0),by decide,by rw [h];rfl⟩
  · rintro ⟨w,hw,he⟩
    apply (collision_iff T).mpr
    intro hinj
    apply hw
    apply hinj
    rw [map_zero]
    change w + (T^2 : Op) w = 0
    rw [he,add_neg_cancel]

/-- One period exactly four is equivalent to the global turn relation. -/
theorem four_cycle_iff (T : Op) :
    T^2 = -1 ↔ ∃ x : Site, (T^4 : Op) x = x ∧ (T^2 : Op) x ≠ x := by
  constructor
  · intro h
    refine ⟨(1,0),?_,?_⟩
    · rw [show 4 = 2+2 by rfl,pow_add,h]
      exact neg_neg ((1,0) : Site)
    · rw [h]
      exact (by decide : -((1,0) : Site) ≠ (1,0))
  · rintro ⟨x,h4,h2⟩
    apply (antipode_iff T).mpr
    refine ⟨x-(T^2 : Op) x,sub_ne_zero.mpr h2.symm,?_⟩
    rw [show 4 = 2+2 by rfl,pow_add] at h4
    change (T^2 : Op) ((T^2 : Op) x) = x at h4
    rw [map_sub,h4,neg_sub]

/-- The same experiment with d copies of the original state tests
negative square laws even for lattice operations which are not onto. -/
theorem det_add_square (T : Op) (d : ℤ) :
    det (d • (1 : Op)+T^2) = (d-det T)^2 + d*(tr T)^2 := by
  have h (x : Site) :
      (d • (1 : Op)+T^2) x = d • x + (tr T • T x - det T • x) := by
    rw [cayley]
    rfl
  unfold det
  rw [h,h]
  simp [tr,det]
  ring

theorem scaled_antipode_iff (T : Op) {d : ℤ} (hd : 0 < d) :
    T^2 = -(d • (1 : Op)) ↔ ∃ w : Site, w ≠ 0 ∧ (T^2 : Op) w = -(d • w) := by
  constructor
  · intro h
    exact ⟨(1,0),by decide,by rw [h];rfl⟩
  · rintro ⟨w,hw,he⟩
    have hz : det (d • (1 : Op)+T^2) = 0 := by
      by_contra h
      apply hw
      apply det_inj h
      rw [map_zero]
      change d • w + (T^2 : Op) w = 0
      rw [he,add_neg_cancel]
    rw [det_add_square] at hz
    have hd' : det T = d := by nlinarith [mul_nonneg hd.le (sq_nonneg (tr T))]
    have ht : tr T = 0 := by
      rw [hd',sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hz
      have hz' : (tr T)^2 = 0 := (mul_eq_zero.mp hz).resolve_left hd.ne'
      nlinarith
    rw [cayley,hd',ht,zero_zsmul,zero_sub]

end Seventh.Turn
