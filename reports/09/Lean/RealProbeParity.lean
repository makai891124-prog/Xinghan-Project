import RealProbeCover
import CountTest

/-! Early correction costs for square and triangular lattices. -/
open Fourth Sixth.Response Seventh.Turn
noncomputable section
namespace Eighth

def common (T : Op) (m : ℤ) : AddSubgroup Site :=
  (plus T m).range ⊔ (minus T m).range

def earlyCost (T : Op) (m : ℤ) : ℤ :=
  (((plus T m).range ⊓ (minus T m).range).index : ℤ)

theorem image_card (T : Op) : ((T.range.index : ℕ) : ℤ) = |det T| := by
  change (count T : ℤ) = _
  exact count_exact T

theorem cost_product (T : Op) (m : ℤ) :
    earlyCost T m * ((common T m).index : ℤ) =
    |m^2 + m*tr T + det T| * |m^2 - m*tr T + det T| := by
  unfold earlyCost common
  rw [← Int.natCast_mul,joint_index,Int.natCast_mul,image_card,image_card,det_plus,det_minus]

theorem common_double (T : Op) (ht : Function.Surjective T) (m : ℤ) (x : Site) :
    (2:ℤ) • x ∈ common T m := by
  obtain ⟨y,rfl⟩ := ht x
  have hp : plus T m y ∈ common T m := AddSubgroup.mem_sup_left ⟨y,rfl⟩
  have hn : minus T m y ∈ common T m := AddSubgroup.mem_sup_right ⟨y,rfl⟩
  have he : (2:ℤ) • T y = plus T m y - minus T m y := by
    change (2:ℤ) • T y = (m • y + T y) - (m • y - T y)
    rw [two_smul]
    abel
  rw [he]
  exact (common T m).sub_mem hp hn

private theorem common_le (T : Op) (ht : Function.Surjective T) (m n k : ℤ)
    (he : m = n + 2*k) : common T m ≤ common T n := by
  refine sup_le ?_ ?_
  · rintro _ ⟨x,rfl⟩
    have hp : plus T n x ∈ common T n := AddSubgroup.mem_sup_left ⟨x,rfl⟩
    have hd := common_double T ht n (k • x)
    change m • x + T x ∈ common T n
    rw [he,add_smul,mul_smul,add_right_comm]
    exact (common T n).add_mem hp hd
  · rintro _ ⟨x,rfl⟩
    have hn : minus T n x ∈ common T n := AddSubgroup.mem_sup_right ⟨x,rfl⟩
    have hd := common_double T ht n (k • x)
    change m • x - T x ∈ common T n
    rw [he,add_smul,mul_smul,add_sub_right_comm]
    exact (common T n).add_mem hn hd

/-- With reversible T the common quotient depends only on the parity of m. -/
theorem common_period (T : Op) (ht : Function.Surjective T) (m n k : ℤ)
    (he : m = n + 2*k) : common T m = common T n :=
  le_antisymm (common_le T ht m n k he) (common_le T ht n m (-k) (by linarith))

theorem common_even (T : Op) (ht : Function.Surjective T) (m : ℤ) (h : Even m) :
    common T m = ⊤ := by
  obtain ⟨k,hk⟩ := h
  rw [common_period T ht m 0 k (by linarith)]
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := ht x
  exact AddSubgroup.mem_sup_left ⟨a,by change (0:ℤ) • a + T a = T a; simp⟩

private theorem common_one_square {T : Op} (h : T^2 = -1) :
    common T 1 = (plus T 1).range := by
  apply sup_eq_left.mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨-T x,?_⟩
  change (1:ℤ) • (-T x) + T (-T x) = (1:ℤ) • x - T x
  have hs : T (T x) = -x := by change (T^2 : Op) x = -x; rw [h]; rfl
  rw [one_zsmul,one_zsmul,map_neg,hs]
  abel

theorem common_odd_square {T : Op} (ht : T^2 = -1) (m : ℤ) (h : Odd m) :
    ((common T m).index : ℤ) = 2 := by
  obtain ⟨k,hk⟩ := h
  rw [common_period T (square_surj ht) m 1 k (by linarith),common_one_square ht,
    image_card,det_plus,(square_trace ht).1,(square_trace ht).2]
  norm_num

private theorem common_one_hex : common hex 1 = ⊤ := by
  apply top_unique
  intro x _
  have hs : hex (hex x) = hex x - x := by
    change (hex^2 : Op) x = _
    rw [hex_law]
    rfl
  refine AddSubgroup.mem_sup_right ⟨hex x,?_⟩
  change (1:ℤ) • hex x - hex (hex x) = x
  rw [one_zsmul,hs]
  abel

theorem common_hex (m : ℤ) : common hex m = ⊤ := by
  rcases Int.even_or_odd m with h|⟨k,hk⟩
  · exact common_even hex hex_reversible m h
  · rw [common_period hex hex_reversible m 1 k (by linarith),common_one_hex]

/-- The cost with an early decision on a square grid (the odd case is multiplied by 2). -/
theorem square_cost {T : Op} (ht : T^2 = -1) (m : ℤ) :
    (Even m → earlyCost T m = (m^2+1)^2) ∧
    (Odd m → 2 * earlyCost T m = (m^2+1)^2) := by
  have he := cost_product T m
  rw [(square_trace ht).1,(square_trace ht).2,mul_zero,add_zero,sub_zero,
      abs_of_nonneg (by positivity),← sq] at he
  constructor
  · intro h
    rw [common_even T (square_surj ht) m h,AddSubgroup.index_top,Int.natCast_one,mul_one] at he
    exact he
  · intro h
    rw [common_odd_square ht m h,mul_comm] at he
    exact he

/-- The cost with an early decision on a triangular grid. -/
theorem hex_cost (m : ℤ) : earlyCost hex m = (m^2+1)^2-m^2 := by
  have he := cost_product hex m
  rw [common_hex,AddSubgroup.index_top,Int.natCast_one,mul_one,
    show tr hex = 1 by decide,show det hex = 1 by decide,mul_one,
    abs_of_nonneg (by nlinarith [sq_nonneg (2*m+1)]),
    abs_of_nonneg (by nlinarith [sq_nonneg (2*m-1)])] at he
  rw [he]
  ring

/-- The ranking between the two shapes reverses when the parity changes. -/
theorem early_ranking {T : Op} (ht : T^2 = -1) {m : ℤ} (hm : 1 ≤ m) :
    (Even m → earlyCost hex m < earlyCost T m) ∧
    (Odd m → earlyCost T m < earlyCost hex m) := by
  rw [hex_cost]
  constructor
  · intro h
    rw [(square_cost ht m).1 h]
    nlinarith
  · intro h
    nlinarith [(square_cost ht m).2 h,sq_nonneg (m^2)]

end Eighth
