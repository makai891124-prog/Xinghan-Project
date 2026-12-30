import SpinTurns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin


def tag (i : ℤ) := if i % 2 = 1 then -(i+1) else i+1

lemma tag_cast (i : ℤ) : (tag i : ℚ) = entry i := by
  unfold tag
  split <;> rename_i t <;> simp [entry,shade,oddLevel,t]

theorem entry_injective : Injective entry := by
  intro i j t
  rw [← tag_cast,← tag_cast] at t
  have w : tag i = tag j := Int.cast_injective t
  unfold tag at w
  split at w <;> split at w <;> omega

def unitAt (m h : ℤ) : ℚ := if h = m then 1 else 0

lemma unit_value (m : ℤ) : unitAt m m = 1 := by simp [unitAt]

lemma value_int (i : ℤ) : ∃ n : ℤ, (n : ℚ) = 2 * entry i := by
  exact ⟨2 * tag i,by simp [tag_cast]⟩

variable {W : Op} {v w : Column} {h : ℤ}

lemma divide_column (d : v h = 0) :
    ∃ n : ℤ, ∃ u : Column, (n : ℚ) = 2 * entry h ∧ v = X u - n • u := by
  obtain ⟨n,e⟩ := value_int h
  let u : Column := fun k => v k / (2 * entry k - 2 * entry h)
  refine ⟨n,u,e,?_⟩
  funext k
  rw [Pi.sub_apply,x_eval,Pi.smul_apply,zsmul_eq_mul,e,← sub_mul]
  by_cases t : k = h
  · simp [t,d]
  · have m : 2 * entry k - 2 * entry h ≠ 0 := by
      intro a
      exact t (entry_injective (mul_left_cancel₀ (by decide : (2:ℚ) ≠ 0) (sub_eq_zero.mp a)))
    exact (mul_div_cancel₀ _ m).symm

theorem off_diag (a : X * W = W * X) (d : v h = 0) : W v h = 0 := by
  obtain ⟨n,u,e,r⟩ := divide_column d
  have y : W (X u) = X (W u) := congrArg (fun B : Op => B u) a.symm
  rw [r,map_sub,map_zsmul,Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,e,y,x_eval,sub_self]

theorem diag (a : X * W = W * X) (d : v h = w h) : W v h = W w h := by
  have t : (v - w) h = 0 := sub_eq_zero.mpr d
  have e := off_diag a t
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at e
  exact e

end Spin

end Xinghan.Plane
