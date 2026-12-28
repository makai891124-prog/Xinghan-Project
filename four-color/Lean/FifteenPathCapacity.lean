import FifteenPathCheck

/-!
沿零答卷反向建立容量分配。每个真正增加秩的问题不占一个复核位，每个不再增加秩的问题只能把这一份容量给一个组。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {c : Spent n} {i : Nat} {q : Link} {t : Nat}

/-- In order, give each further check to a single group. The final check
    has capacity 2^0-1=0. This zero is essential. -/
def grant : List Nat → Nat → Nat
  | [], _ => 0
  | i::l, j => grant l j + if i=j then 2^l.length-1 else 0

def room (s : Blocks n) (c : Spent n) (t : Nat) :=
  ∃ l : List Nat,
    amount n (clean c) * 2^l.length = 2^t ∧
    ∀ j k, 2^k ≤ amount n (fixed s c j) →
      k*amount n (clean c)+amount n (spent s c j) ≤ grant l j*amount n (clean c)

theorem fresh_room (h : Hist s c) (g : confined s i q) (f : Fresh c q)
    (z : room s (step c q false) t) : room s c (t+1) := by
  obtain ⟨l,a,r⟩ := z
  have d := split_clean h f
  refine ⟨l,?_,?_⟩
  · rw [← d,Nat.mul_right_comm,a,Nat.pow_succ]
  intro j k b
  have p := split_paid h g f j
  by_cases u : i=j
  · subst j
    have m := split_fixed h g f
    rw [ite_eq_left rfl] at p
    cases k with
    | zero =>
      have v : 2^0 ≤ amount n (fixed s (step c q false) i) := by omega
      have z := Nat.mul_le_mul_right 2 (r i 0 v)
      rw [Nat.zero_mul,Nat.zero_add,Nat.mul_assoc,d] at z
      rw [Nat.zero_mul,Nat.zero_add]
      omega
    | succ k =>
      rw [Nat.pow_succ,←m] at b
      have v := Nat.le_of_mul_le_mul_right b (by decide)
      have z := Nat.mul_le_mul_right 2 (r i k v)
      rw [Nat.add_mul,Nat.mul_assoc,d,p,Nat.mul_assoc,d] at z
      rw [Nat.succ_mul]
      omega
  have v := r j k (by rw [stable_fixed g u];exact b)
  rw [ite_eq_right u,Nat.add_zero] at p
  have z := Nat.mul_le_mul_right 2 v
  rw [Nat.add_mul,Nat.mul_assoc,d,p,Nat.mul_assoc,d] at z
  exact z

theorem checked_room (h : Hist s c) (g : confined s i q) (f : ¬Fresh c q)
    (z : room s (step c q false) t)
    (other : Solves t (step c q true)) : room s c (t+1) := by
  obtain ⟨l,a,r⟩ := z
  rw [check_clean f] at a
  refine ⟨i::l,?_,?_⟩
  · rw [List.length_cons,Nat.pow_succ,←Nat.mul_assoc,a,Nat.pow_succ]
  intro j k b
  have p := r j k (by rw [check_fixed f];exact b)
  rw [check_clean f] at p
  rw [grant,Nat.add_mul]
  by_cases u : i=j
  · subst j
    rw [ite_eq_left rfl]
    have z := check_mass f s i other
    have d : (2^l.length-1)*amount n (clean c)+amount n (clean c)=2^t := by
      have y := pow_enough l.length
      rw [←Nat.succ_mul,show Nat.succ (2^l.length-1)=2^l.length by omega,Nat.mul_comm,a]
    omega
  rw [ite_eq_right u,Nat.zero_mul,Nat.add_zero]
  rwa [check_else h g f u] at p

end Xinghan.Marked.Contact.Span.Echo.Local
