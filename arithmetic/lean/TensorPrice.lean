import Conjectures.Goldbach.Hpz68mConditional
namespace Xinghan.TensorPrice
open Finset
set_option maxHeartbeats 1300000

def q (p : ℚ) : ℚ := 1/(4*p-3)
def gain (p : ℚ) : ℚ := 4*p-2

theorem positive (p : ℚ) (hp : 1 < p) :
    0 < q p ∧ q p < 1 ∧ 0 < gain p := by
  have h : 1 < 4*p-3 := by linarith
  unfold q gain
  exact ⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith : (0:ℚ)<4*p-3)).mpr h,by linarith⟩

theorem first (p : ℚ) (hp : 1 < p) :
    1-q p+q p*gain p = 2 := by
  have h : 4*p-3 ≠ 0 := by linarith
  unfold q gain
  field_simp
  ring

theorem second (p : ℚ) (hp : 1 < p) :
    1-q p+q p*(gain p)^2 = 4*p := by
  have h : 4*p-3 ≠ 0 := by linarith
  unfold q gain
  field_simp
  ring

theorem ratio (p : ℚ) (hp : 1 < p) :
    (1-q p+q p*gain p)^2/(1-q p+q p*(gain p)^2) = 1/p := by
  rw [first _ hp,second _ hp]
  have : 0 < p := by linarith
  field_simp
  ring

theorem cell_cost (n : ℕ) (p : Fin n → ℚ) (hp : ∀ i, 1 < p i)
    (S : Finset (Fin n)) (z : Fin n → Bool) (c : ℚ) :
    let W := fun x : Fin n → Bool => ∏ i, if x i then q (p i) else 1-q (p i)
    let Y := fun x : Fin n → Bool => ∏ i, if x i then gain (p i) else 1
    let C := Finset.univ.filter fun x : Fin n → Bool => ∀ i ∈ S, x i = z i
    let μ := (∏ i ∈ S, if z i then gain (p i) else 1) * ∏ _i ∈ Sᶜ, (2:ℚ)
    (∑ x ∈ C, W x * (Y x-c)^2) =
      (1-1/(∏ i ∈ Sᶜ, p i)) * (∑ x ∈ C, W x * (Y x)^2) +
      (∑ x ∈ C, W x) * (c-μ)^2 := by
  have h := Conjectures.Goldbach.Hpz68mConditional n (fun i => q (p i))
    (fun i => gain (p i)) S z c (fun i => positive _ (hp i))
  dsimp only at h ⊢
  have e : (∏ i ∈ Sᶜ, (1-q (p i)+q (p i)*gain (p i))^2 /
      (1-q (p i)+q (p i)*(gain (p i))^2)) = 1/(∏ i ∈ Sᶜ, p i) := by
    rw [prod_congr rfl (fun i _ => ratio (p i) (hp i)),prod_div_distrib,prod_const_one]
  have f : (∏ i ∈ Sᶜ, (1-q (p i)+q (p i)*gain (p i))) = ∏ _i ∈ Sᶜ, (2:ℚ) :=
    prod_congr rfl fun i _ => first _ (hp i)
  rw [e,f] at h
  exact h

theorem tolerance (x e : ℚ) (hx : 0 < x) (he : e < 1) :
    1-1/x ≤ e ↔ x ≤ 1/(1-e) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-e),sub_le_comm,le_div_iff₀ hx]
  rw [mul_comm]
end Xinghan.TensorPrice

