import Truncate
namespace Xinghan.Stability
open PrimeStep PeakDescent
open scoped Classical
set_option maxHeartbeats 1600000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

def defect (f : ℕ → ℤ) (x : ℕ) := f (2*x) - (2 * (x:ℤ))^2

structure Tolerant (m : ℕ) (f : ℕ → ℤ) : Prop where
  prime : ∀ p : ℕ, p.Prime → f p = (p:ℤ)^2
  anchor : ∀ k < m, defect f k = 0
  pairs : ∀ p q : ℕ, p.Prime → q.Prime → q ≤ p →
    |f (p+q)+f (p-q)-2*f p-2*f q| ≤ 1

variable {f : ℕ → ℤ}

theorem identity (h : q ≤ p) :
    ((↑(p+q : ℕ) : ℤ)^2 + (↑(p-q : ℕ) : ℤ)^2) = 2*(p:ℤ)^2 + 2*(q:ℤ)^2 := by
  rw [Nat.cast_add,Nat.cast_sub h]
  ring

theorem defect_form (f : ℕ → ℤ) (x : ℕ) :
    defect f x = f (2*x) - (↑(2*x : ℕ) : ℤ)^2 := by simp [defect]

theorem local_bound (hm : 2 < m) (h : Tolerant m f) (e : Fall x y) :
    |defect f x + defect f y| ≤ 1 := by
  cases e with
  | pin i hi hs =>
    rw [h.anchor _ (lt_of_le_of_lt hs hm),h.anchor 0 (by omega)]
    norm_num
  | pair p q hp hq hl op oq =>
    have w := h.pairs p q hp hq hl
    rw [h.prime p hp,h.prime q hq] at w
    rw [defect_form,defect_form,show 2*((p+q)/2)=p+q by omega,
      show 2*((p-q)/2)=p-q by omega]
    rw [abs_le] at w ⊢
    have := identity hl
    omega

theorem bound (hm : 2 < m) (h : Tolerant m f) (e : Route m x d) :
    |defect f x| ≤ (d:ℤ) := by
  induction e with
  | done h₀ => simp [h.anchor _ h₀]
  | step g _ ih =>
    rw [abs_le] at ih ⊢
    rcases g with w|w
    · have := abs_le.mp (local_bound hm h w)
      omega
    have := abs_le.mp (local_bound hm h w)
    omega

noncomputable def response (m B n : ℕ) : ℤ :=
  if n%2 = 0 then
    if (n/2)%2 = 0 then (level m B (n/2) : ℤ) else -(level m B (n/2) : ℤ)
  else 0

noncomputable def probe (m B n : ℕ) : ℤ := (n : ℤ)^2 + response m B n

theorem response_even (m B x : ℕ) :
    response m B (2*x) = if x%2 = 0 then (level m B x : ℤ) else -(level m B x : ℤ) := by
  simp [response]

theorem small (B : ℕ) (hx : x < m) : response m B (2*x) = 0 := by
  simp [response_even,level_zero hx]

theorem response_prime (hm : 2 < m) (B : ℕ) (h : p.Prime) : response m B p = 0 := by
  rcases h.eq_two_or_odd with rfl|z
  · simpa using small B (show 1 < m by omega)
  simp [response,z]

theorem response_pair (hm : 2 < m) (B : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : q ≤ p) :
    |response m B (p+q) + response m B (p-q)| ≤ 1 := by
  rcases hq.eq_two_or_odd with h|h
  · subst q
    rcases hp.eq_two_or_odd with s|s
    · subst p
      have a : response m B 4 = 0 := small B (by omega : 2 < m)
      have b : response m B 0 = 0 := small B (by omega : 0 < m)
      norm_num [a,b]
    simp [response,show (p+2)%2 = 1 by omega,show (p-2)%2 = 1 by omega]
  have o := hp.eq_two_or_odd.resolve_left (by have := hq.two_le; omega)
  have e := Fall.pair _ _ hp hq hl o h
  have a := lip (m:=m) (B:=B) (.inl e)
  have b := lip (m:=m) (B:=B) (.inr e)
  have u := response_even m B ((p+q)/2)
  have v := response_even m B ((p-q)/2)
  rw [show 2*((p+q)/2) = p+q by omega] at u
  rw [show 2*((p-q)/2) = p-q by omega] at v
  rw [u,v,abs_le]
  split_ifs <;> omega

theorem realizes (m B x : ℕ) : |defect (probe m B) x| = (level m B x:ℤ) := by
  rw [defect_form]
  simp only [probe,add_sub_cancel_left,response_even]
  split <;> simp

theorem feasible (hm : 2 < m) (B : ℕ) : Tolerant m (probe m B) := by
  constructor
  · intro p hp
    simp [probe,response_prime hm B hp]
  · intro k hk
    rw [defect_form]
    simp [probe,small B hk]
  intro p q hp hq hl
  have a := response_pair hm B hp hq hl
  simp only [probe,response_prime hm B hp,response_prime hm B hq]
  rw [abs_le] at a ⊢
  have := identity hl
  omega

end Xinghan.Stability
