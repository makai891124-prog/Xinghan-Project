import FifteenPriorDual

/-!
任意自然数人数可作为大进制的每一位。若要还原 31 格，摘要可能取到的名字至少要与输入一样多。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}

def digits (b n : Nat) : Nat → Nat
  | 0 => n%b
  | i+1 => digits b (n/b) i

theorem small_digit (p : 0<b) (n i : Nat) : digits b n i<b := by
  induction i generalizing n with
  | zero => exact Nat.mod_lt _ p
  | succ i ih => exact ih _

theorem uncode (p : 0<b) (u : n<b^k) (v : m<b^k)
    (h : ∀ i<k,digits b n i=digits b m i) : n=m := by
  induction k generalizing n m with
  | zero => simp at u v; exact u.trans v.symm
  | succ k ih =>
    rw [Nat.pow_succ] at u v
    have a := ih ((Nat.div_lt_iff_lt_mul p).mpr u) ((Nat.div_lt_iff_lt_mul p).mpr v)
      (fun i f => h (i+1) (by omega))
    have j : n%b=m%b := h 0 (by omega)
    rw [← Nat.mod_add_div n b,a,j,Nat.mod_add_div]

def pack (b : Nat) : List Nat → Nat
  | [] => 0
  | h::t => h+b*pack b t

theorem space {t : List Nat} (u : ∀ i∈t,i<b) : pack b t<b^t.length := by
  induction t with
  | nil => simp [pack]
  | cons h t ih =>
    rw [List.forall_mem_cons] at u
    have a := Nat.mul_le_mul_left b (ih u.2)
    rw [Nat.mul_succ] at a
    rw [pack,List.length_cons,Nat.pow_succ,Nat.mul_comm (b^_)]
    omega

theorem unpack {s t : List Nat} (u : ∀ i∈s,i<b) (v : ∀ i∈t,i<b)
    (k : s.length=t.length) (a : pack b s=pack b t) : s=t := by
  induction s generalizing t with
  | nil => exact (List.eq_nil_of_length_eq_zero k.symm).symm
  | cons h s ih =>
    cases t with
    | nil => simp at k
    | cons g t =>
      rw [List.forall_mem_cons] at u v
      rw [pack,pack] at a
      have p : 0<b := by omega
      have z := congrArg (·%b) a
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.1,Nat.mod_eq_of_lt v.1] at z
      have r := congrArg (·/b) a
      simp only [Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt u.1,Nat.div_eq_of_lt v.1,Nat.zero_add] at r
      rw [z,ih u.2 v.2 (by simpa using k) r]

abbrev Crowd := Nat → Nat
def Identifies (f : Crowd → List Nat) (b : Nat) :=
  ∀ X Y : Crowd,(∀ i<31,X i<b) → (∀ i<31,Y i<b) →
    f X=f Y → ∀ i<31,X i=Y i

theorem capacity (p : 0<b) (f : Crowd → List Nat)
    (u : ∀ X : Crowd,(∀ i<31,X i<b) → (f X).length=k ∧ ∀ i∈f X,i<a)
    (h : Identifies f b) : b^31≤a^k := by
  have v (n : Nat) := u (digits b n) (fun i _ => small_digit p _ _)
  apply Recall.cardinal (fun i => pack a (f (digits b i)))
  · intro i _; rw [← (v i).1]; exact space (v i).2
  intro i r j s t
  have z := unpack (v i).2 (v j).2 ((v i).1.trans (v j).1.symm) t
  exact uncode p r s (h _ _ (fun i _ => small_digit p _ _) (fun j _ => small_digit p _ _) z)

end Xinghan.Marked.Listen.Hear.Census
