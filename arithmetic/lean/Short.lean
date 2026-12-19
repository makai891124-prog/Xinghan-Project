import Reverse

namespace Xinghan.Dilate
open Finset
variable {N : ℕ}

theorem central_inj {x y k : ℕ} (hx : N ≤ 3*x) (hx' : 3*x ≤ 2*N)
    (hy : N < 3*y) (hy' : 3*y < 2*N)
    (hk : k = 2 ∨ k = 3) (he : (k:ZMod N)*x = (k:ZMod N)*y) : x = y := by
  have f {u v : ℕ} (h : v ≤ u) (h' : 3*(u-v)<N)
      (hh : (k:ZMod N)*u = (k:ZMod N)*v) : u = v := by
    have e := lift_small (n:=N) (x:=k*(u-v)) (y:=0) (by rcases hk with rfl|rfl <;> omega)
      (by omega) (by rw [Nat.cast_mul,Nat.cast_sub h,mul_sub,hh,sub_self,Nat.cast_zero])
    rcases hk with rfl|rfl <;> omega
  rcases le_total y x with h|h
  · exact f h (by omega) he
  · exact (f h (by omega) he.symm).symm

theorem central_prime {r : ℕ} (hn : 27 < N) (h4 : 4 ∣ N) (hr : r ∈ windows N 3) :
    N < 3*r ∧ 3*r < 2*N ∧ IsUnit (r:ZMod N) := by
  obtain ⟨_,hp,hl,hu⟩ := mem_filter.mp hr
  norm_num at hu
  have ne : ¬ r ∣ N := by
    obtain ⟨b,hb⟩ := h4
    rw [hb]
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 4) h
      omega
    · have := Nat.le_of_dvd (show 0 < b by omega) h
      omega
  refine ⟨?_,?_,ZMod.isUnit_prime_of_not_dvd hp ne⟩
  · by_contra! h
    exact ne ⟨3,by omega⟩
  · by_contra! h
    have t : r ∣ 2*N := ⟨3,by omega⟩
    rcases hp.dvd_mul.mp t with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · exact ne h

variable [NeZero N]

/-- Any nonidentity short translate of either sign gives no active rows.
For the negative sign the unshifted case is included. -/
theorem empty_short {h : ZMod N} {k : ℕ} (hn : 27 < N) (h4 : 4 ∣ N)
    (hk : k = 2 ∨ k = 3) (hne : h ≠ 1)
    (hs : (k:ZMod N)*h = k ∨ (k:ZMod N)*h = -(k:ZMod N)) :
    observed N 3 h = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨hm,hw,hl,hu,ha⟩ := mem_filter.mp hp
  norm_num at hu
  let r := (h*(p:ZMod N)).val
  have hr : (r:ZMod N) = h*p := ZMod.natCast_zmod_val _
  obtain ⟨ha',hb,ht⟩ := central_prime hn h4 hw
  rcases hs with hs|hs
  · have eq : p = r := central_inj hl hu ha' hb hk (by rw [hr,← mul_assoc,hs])
    rw [eq] at hr
    exact hne (ht.mul_left_inj.mp (by rw [one_mul];exact hr.symm))
  · have eq : N-p = r := central_inj (by omega) (by omega) ha' hb hk (by
      rw [hr,← mul_assoc,hs,Nat.cast_sub (show p ≤ N by omega),ZMod.natCast_self]; ring)
    have pr : r.Prime := (mem_filter.mp hw).2.1
    rw [eq] at ha
    exact ha (large_prime_tag (j:=3) hn pr ha'.le)
end Xinghan.Dilate
