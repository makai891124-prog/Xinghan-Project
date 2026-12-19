import RecedeGate

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

theorem common_divisor (e : Ray r x) (p : 0 < x)
    (u : m ∣ r) (v : m ∣ x) : m = 1 := by
  have j := (Nat.dvd_prime e.2.1).mp (dvd_add u v)
  have k := (Nat.dvd_prime e.2.2).mp (Nat.dvd_sub u v)
  have := e.1
  omega

theorem support (e : Ray r x) (p : 0 < x) (j : m ∣ 12*r) (k : m ∣ 12*x) : m ∣ 12 := by
  have t : Nat.gcd r x = 1 :=
    common_divisor e p (Nat.gcd_dvd_left r x) (Nat.gcd_dvd_right r x)
  have v := Nat.dvd_gcd j k
  simpa only [Nat.gcd_mul_left,t,mul_one] using v

theorem separate_labels (e : Ray r x) (p : 0 < x) (j : 12 < m) :
    ¬m ∣ 6*(2*r) ∨ ¬m ∣ 6*(2*x) := by
  by_contra! z
  have v := support e p (m:=m) (by convert z.1 using 1;omega)
    (by convert z.2 using 1;omega)
  exact j.not_ge (Nat.le_of_dvd (by decide) v)

end Xinghan.Recede

#print axioms Xinghan.Recede.common_divisor
#print axioms Xinghan.Recede.support
#print axioms Xinghan.Recede.separate_labels

