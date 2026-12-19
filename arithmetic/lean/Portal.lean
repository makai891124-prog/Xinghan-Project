import Conjectures.Goldbach.Hpi18vPatternDegree

namespace Xinghan.Portal
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def small (P : Finset (Finset ℕ)) (A : Finset ℕ) :=
  A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ Nat.log 2 P.card)

theorem switch (I : Finset ℕ) (P : Finset (Finset ℕ))
    (h : ∅ ∈ P) (s : ∀ A ∈ P, A ⊆ I) (m k N d : ℕ)
    (bound : P.card < 2^(k+1)) (hm : 1 ≤ m)
    (price : ∀ q ∈ I, q ≤ m) (cap : (d * m^k)^2 ≤ N) :
    ∃ c : Finset ℕ → ℚ, ∀ A ∈ P,
      (∀ B ∈ small P A, (d * ∏ q ∈ B, q)^2 ≤ N) ∧
      (∀ z : ℚ, z + (∑ B ∈ small P A, c B * z) = if A = ∅ then z else 0) := by
  let f : Finset ℕ → ℚ := fun X => if X = ∅ then 0 else -1
  obtain ⟨c,hc⟩ := Conjectures.Goldbach.Hpi18vPatternDegree I P h s f (by simp [f])
  refine ⟨c,fun A ha => ⟨?_,?_⟩⟩
  · intro B hb
    obtain ⟨hba,_,hsize⟩ := mem_filter.mp hb
    have bk : B.card ≤ k := by
      have := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero k) bound
      omega
    have prod : (∏ q ∈ B, q) ≤ m^k := by
      calc
        _ ≤ ∏ _q ∈ B, m := Finset.prod_le_prod (fun i hi => price i (s A ha (mem_powerset.mp hba hi)))
        _ = m^B.card := Finset.prod_const _
        _ ≤ _ := Nat.pow_le_pow_right hm bk
    exact le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left d prod) _) cap
  · intro z
    rw [← sum_mul]
    have cA : (∑ B ∈ small P A, c B) = f A := (hc A ha).symm
    rw [cA]
    by_cases a : A = ∅ <;> simp [f,a]

theorem one_relation (g r u v : ℝ) (hr : 0 < r) (hv : 0 ≤ v)
    (obs : g^2 ≤ v*u) (hu : 0 ≤ u) (t : ℝ) :
    t^2 / (r+v) ≤ u + (t+g)^2 / r := by
  have hvp : 0 < r+v := by positivity
  field_simp
  by_cases h : v = 0
  · subst v
    have h0 : g = 0 := by nlinarith
    subst g
    nlinarith [mul_nonneg (sq_nonneg r) hu]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hv (Ne.symm h))
  nlinarith only [sq_nonneg (v*t+(v+r)*g),
    mul_le_mul_of_nonneg_left obs (show 0 ≤ r*(r+v) by positivity)]

theorem compensator (t r v : ℝ) (hr : 0 < r) (hv : 0 ≤ v) :
    v * (t/(r+v))^2 + (t - v * t / (r+v))^2 / r = t^2 / (r+v) := by
  field_simp
  ring

theorem four (t : ℝ) : (t/4)^2 + (t/4)^2 + (-t/4)^2 + (-t/4)^2 = t^2/4 := by
  ring

theorem barrier {t : ℝ} (ht : |t| ≤ 1494/1585) :
    2709/1585 + t^2/4 < 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at h
  linarith
theorem star (s a b c u v : ℝ) :
    2*s - (s+a) - (s+b) - (s+c) + (s+a+b+c+u+v) = u+v := by ring

theorem triangle (s a b c u v : ℝ) :
    s - 2*(s+a) + (s+a+b+u) + (s+a+c+v) - (s+b+c) = u+v := by ring

theorem old (a b c u v : ℝ) :
    (1+a+b+u)+(1+a+c+v)-2*(1+a)-(1+b)-(1+c)=u+v-2 := by ring

theorem five_lower (p q a b c t : ℝ) (h : 2*p-q-a-b+c=t) :
    t^2 ≤ 8*(p^2+q^2+a^2+b^2+c^2) := by
  subst t
  let r := 2*p-q-a-b+c
  have h0 := sq_nonneg (8*p-2*r)
  have h1 := sq_nonneg (8*q+r)
  have h2 := sq_nonneg (8*a+r)
  have h3 := sq_nonneg (8*b+r)
  have h4 := sq_nonneg (8*c-r)
  dsimp [r] at *
  linarith only [h0,h1,h2,h3,h4]

theorem ten_lower {u E F : ℝ} (a : u^2 ≤ 8*E) (b : (u-2)^2 ≤ 8*F) :
    1/4 ≤ E+F := by nlinarith [sq_nonneg (u-1)]

theorem reuse (t r v k : ℝ) (hr : 0 < r) (hv : 0 ≤ v) (hk : 0 ≤ k) :
    t^2*(k+1)/(r+(k+1)*v) - t^2*k/(r+k*v) =
      t^2*r/((r+k*v)*(r+(k+1)*v)) := by
  field_simp
  ring

theorem threshold (t r v k b : ℝ) (hr : 0 < r) (hv : 0 ≤ v) (hk : 0 ≤ k) :
    b ≤ t^2*k/(r+k*v) ↔ b*r ≤ k*(t^2-b*v) := by
  rw [le_div_iff₀ (by positivity : 0 < r+k*v)]
  constructor <;> intro h <;> linarith
end
end Xinghan.Portal
