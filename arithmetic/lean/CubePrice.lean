import ExactParity
namespace Xinghan.Cube
open Parity Finset

variable {N j : ℕ} {D T : Pattern} {w : ℕ →₀ ℚ}

def visible (N j : ℕ) (D : Pattern) : Prop :=
  D ⊆ primePool N ∧ N < (∏ q ∈ D, q)^2 ∧
  ∀ A ⊆ D, A ≠ ∅ → 0 < freq N j A

def price (N j : ℕ) (D : Pattern) : ℚ :=
  ∑ A ∈ (primePool N).powerset.erase ∅, if A ⊆ D then 1 / freq N j A else 0

theorem square (A D : Pattern) :
    (wave D A)^2 = if A ⊆ D then 1 else 0 := by
  unfold wave
  split
  · rw [← pow_mul,mul_comm, pow_mul]
    norm_num
  · norm_num

theorem cross (A D T : Pattern) :
    (wave D A+wave T A)^2 =
      (wave D A)^2 + (wave T A)^2 + 2*(wave (D ∩ T) A)^2 := by
  have h : wave D A * wave T A = (wave (D ∩ T) A)^2 := by
    unfold wave
    simp only [subset_inter_iff]
    by_cases hd : A ⊆ D <;> by_cases ht : A ⊆ T <;> simp [hd,ht,sq]
  rw [add_sq, mul_assoc, h]
  ring

theorem unobserved (h : visible N j D) {A : Pattern} (he : A ≠ ∅)
    (hz : freq N j A = 0) : wave D A = 0 :=
  ite_eq_right fun hs => (h.2.2 A hs he).ne' hz

theorem single (hn : 0 < N) (h : visible N j D) (hw : allowed N w) :
    1 ≤ price N j D * energy N (activeRows N j) w := by
  have hf : wavesOK N {D} := by
    intro U hu
    obtain rfl := mem_singleton.mp hu
    exact ⟨h.1,h.2.1⟩
  have hv : valid N j (mix {D} (fun _ => 1)) := by
    intro A _ he hz
    simpa [mix] using unobserved h he hz
  have cost : loss N j {D} (fun _ => 1) = price N j D := by
    unfold loss price
    refine sum_congr rfl fun A _ => ?_
    simp only [mix,sum_singleton,one_mul,square]
    split <;> simp
  have e := overlap_certificate N j hn _ _ hf hv w hw
  simpa [cost] using e

theorem joint (hn : 0 < N) (h : visible N j D) (k : visible N j T)
    (hne : D ≠ T) (hw : allowed N w) :
    4 ≤ (price N j D + price N j T + 2*price N j (D ∩ T)) *
      energy N (activeRows N j) w := by
  have hf : wavesOK N {D,T} := by
    intro U hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨k.1,k.2.1⟩
  have hv : valid N j (mix {D,T} (fun _ => 1)) := by
    intro A _ he hz
    simp [mix,hne,unobserved h he hz,unobserved k he hz]
  have cost : loss N j {D,T} (fun _ => 1) =
      price N j D + price N j T + 2*price N j (D ∩ T) := by
    unfold loss price
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    simp only [mix,sum_pair hne,one_mul,cross,square,add_div]
    simp only [subset_inter_iff]
    by_cases hd : A ⊆ D <;> by_cases ht : A ⊆ T <;> simp [hd,ht]
    ring
  have e := overlap_certificate N j hn _ _ hf hv w hw
  norm_num [sum_pair hne,cost] at e
  exact e

theorem mix_price (g h c t : ℚ) :
    (g+h-2*c)*(t^2*g+(1-t)^2*h+2*t*(1-t)*c) =
       g*h-c^2+((g+h-2*c)*t-(h-c))^2 := by ring

theorem optimum (g h c : ℚ) (hh : 0 < g+h-2*c) :
    IsLeast {e : ℚ | ∃ t : ℚ, e = t^2*g+(1-t)^2*h+2*t*(1-t)*c}
      ((g*h-c^2)/(g+h-2*c)) := by
  constructor
  · let u := (h-c)/(g+h-2*c)
    refine ⟨u, (div_eq_iff hh.ne').mpr ?_⟩
    rw [mul_comm _ (g+h-2*c),mix_price]
    simp [u,mul_div_cancel₀ _ hh.ne']
  · rintro _ ⟨t,rfl⟩
    rw [div_le_iff₀ hh,mul_comm _ (g+h-2*c),mix_price]
    exact le_add_of_nonneg_right (sq_nonneg _)

end Xinghan.Cube
