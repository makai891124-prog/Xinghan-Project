import UniformEnergy

namespace Xinghan.Uniform
open ArithmeticFunction

theorem tail_size {N j p a b u : ℕ} (hj : 3 ≤ j) (hn : j^3 < N)
    (hp : p ∈ windows N j) (ha : a^3 ≤ N) (hb : b^3 ≤ N)
    (hab : N < (a*b)^2) (he : N-p = a*b*u) :
    1 < u ∧ u^2 < N := by
  obtain ⟨hr,_,_,hu⟩ := Finset.mem_filter.mp hp
  have hpN := Finset.mem_range.mp hr
  have hmin : N ≤ j*(N-p) := by
    have hd := Nat.mul_le_mul_right N (show 1 ≤ j by omega)
    rw [one_mul] at hd
    rw [Nat.sub_mul,one_mul] at hu
    rw [Nat.mul_sub]
    omega
  have hN : 0 < N := by omega
  have hc : a*b < N-p := by
    by_contra! hs
    have h₁ := hmin.trans (Nat.mul_le_mul_left j hs)
    apply (Nat.pow_le_pow_left h₁ 3).not_gt
    calc
      _ = j^3*(a^3*b^3) := by ring
      _ ≤ j^3*(N*N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
      _ < N*(N*N) := Nat.mul_lt_mul_of_pos_right hn (by positivity)
      _ = N^3 := by ring
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_left (a*b) h
    rw [mul_one,← he] at this
    omega
  · by_contra! h
    have hv : N*N < (a*b)^2*u^2 :=
      (Nat.mul_lt_mul_of_pos_right hab hN).trans_le (Nat.mul_le_mul_left _ h)
    rw [← mul_pow,← he] at hv
    exact hv.not_ge (by rw [← pow_two]; exact Nat.pow_le_pow_left (Nat.sub_le N p) _)

theorem small_tail {N j p u : ℕ} {T : Finset ℕ} (ht : pack N j T) (hp : p ∈ T)
    (hd : u ∣ N-p) (hu : 1 < u) (hu' : u^2 < N) :
    u.Prime ∨ ∃ r ∈ label N p, u = r*r := by
  by_cases h : u.Prime
  · exact Or.inl h
  let r := u.minFac
  let s := u/r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr' : r ∣ u := Nat.minFac_dvd u
  have he : r*s=u := Nat.mul_div_cancel' hr'
  have hle : r ≤ s := Nat.minFac_le_div (by omega) h
  have hnr := hr.two_le
  have hns := hnr.trans hle
  have hs' : s ∣ u := ⟨r,by rw [mul_comm,he]⟩
  have h₁ : r^3 ≤ N := by
    exact (show r^3 ≤ r^4 from Nat.pow_le_pow_right (by omega) (by decide)).trans
      ((show r^4 ≤ u^2 by
        rw [show r^4=(r*r)^2 by ring]
        exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ hle).trans he.le) 2).trans hu'.le)
  have hz := activeNZ N j p (ht.1 hp)
  have hmem : r ∈ label N p :=
    Finset.mem_filter.mpr ⟨hr.mem_primeFactors (hr'.trans hd) hz,h₁⟩
  have h₆ : N < r^6 := by
    by_contra! hbad
    exact lt_irrefl r (label_floor ht hbad hp hmem)
  have h₂ : s^3 ≤ N := by
    by_contra! hbad
    apply (Nat.pow_lt_pow_left hu' (by decide : 3 ≠ 0)).not_ge
    calc
      N^3 = N*N^2 := by ring
      _ ≤ r^6*(s^3)^2 := Nat.mul_le_mul h₆.le (Nat.pow_le_pow_left hbad.le _)
      _ = (u^2)^3 := by rw [← he]; ring
  have hs : s.Prime := by
    by_contra hc
    have hmin : r ≤ s.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : s ≠ 1)).two_le ((Nat.minFac_dvd s).trans hs')
    apply (h₆.trans_le (show r^6 ≤ u^2 from ?_)).not_ge hu'.le
    rw [show r^6=(r^3)^2 by ring]
    exact Nat.pow_le_pow_left (by
      rw [pow_succ',← he]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmin 2).trans
        (Nat.minFac_sq_le_self (by omega) hc))) 2
  have hmem' : s ∈ label N p :=
    Finset.mem_filter.mpr ⟨hs.mem_primeFactors (hs'.trans hd) hz,h₂⟩
  have heq : r = s := by
    by_contra hne
    have := (ht.2 p hp).2 _ hmem _ hmem' hne
    rw [he] at this
    omega
  exact Or.inr ⟨r,hmem,by rw [← he,heq]⟩

def cubeTimesPrime (N j p : ℕ) : Prop :=
  p ∈ activeRows N j ∧ ∃ x y, x ∈ label N p ∧ y ∈ label N p ∧ x ≠ y ∧ N-p = x^3*y

theorem factor_parity {N j p : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T) (hp : p ∈ T) :
    cardFactors (N-p) = 3 ∨ (cardFactors (N-p) = 4 ∧ cubeTimesPrime N j p) := by
  obtain ⟨hk,hu⟩ := ht.2 p hp
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hk
  obtain ⟨h₁,ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨h₂,hb'⟩ := Finset.mem_filter.mp hb
  have pa := Nat.prime_of_mem_primeFactors h₁
  have pb := Nat.prime_of_mem_primeFactors h₂
  have hdiv := ((Nat.coprime_primes pa pb).mpr hab).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors h₁) (Nat.dvd_of_mem_primeFactors h₂)
  obtain ⟨u,he⟩ := hdiv
  obtain ⟨h₃,h₄⟩ := tail_size hj hn (Finset.mem_filter.mp (ht.1 hp)).1
    ha' hb' (hu a ha b hb hab) he
  have hd : u ∣ N-p := ⟨a*b,by rw [mul_comm u,← he]⟩
  have hec : cardFactors (N-p) = 2 + cardFactors u := by
    rw [he,cardFactors_mul (mul_ne_zero pa.ne_zero pb.ne_zero) (by omega),
      cardFactors_mul pa.ne_zero pb.ne_zero,cardFactors_apply_prime pa,cardFactors_apply_prime pb]
  rcases small_tail ht hp hd h₃ h₄ with hprime | ⟨r,hr,her⟩
  · left
    rw [hec,cardFactors_apply_prime hprime]
  have pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  right
  refine ⟨?_,ht.1 hp,?_⟩
  · rw [hec,her,cardFactors_mul pr.ne_zero pr.ne_zero,cardFactors_apply_prime pr]
  rcases eq_or_ne r a with harr | harr
  · exact ⟨a,b,ha,hb,hab,by rw [he,her,harr]; ring⟩
  rcases eq_or_ne r b with hbrr | hbrr
  · exact ⟨b,a,hb,ha,hab.symm,by rw [he,her,hbrr]; ring⟩
  have huo := hu r hr a ha harr
  have hvo := hu r hr b hb hbrr
  have hf : N*N < (r*a)^2 * (r*b)^2 :=
    (Nat.mul_lt_mul_of_pos_right huo (show 0 < N by omega)).trans_le
      (Nat.mul_le_mul_left _ hvo.le)
  have hg : (r*a)^2*(r*b)^2=(N-p)^2 := by rw [he,her]; ring
  rw [hg,← pow_two] at hf
  exact (hf.not_ge (Nat.pow_le_pow_left (Nat.sub_le N p) 2)).elim

theorem liouville_test {N j p : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T) (hp : p ∈ T) :
    liouville (N-p) = 1 ↔ cubeTimesPrime N j p := by
  rw [liouville_apply (activeNZ N j p (ht.1 hp))]
  rcases factor_parity hj hn ht hp with h | ⟨h,hc⟩
  · rw [h]
    constructor
    · norm_num
    · rintro ⟨_,x,y,hx,hy,_,he⟩
      have px := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hx).1
      have py := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hy).1
      rw [he,cardFactors_mul (pow_ne_zero _ px.ne_zero) py.ne_zero,cardFactors_pow,
        cardFactors_apply_prime px,cardFactors_apply_prime py] at h
      omega
  · simp [h,hc]

end Xinghan.Uniform
