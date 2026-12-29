import Mathlib

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
  The three port colours are the three nonzero elements of a field of order four.
  A word records either one colour or the count of dots (0, 1 or 2) on each port.
  We do not assume any assignment satisfying a graph in this file.
-/

abbrev D := Fin 3
abbrev Word (n : ℕ) := Fin n → D
abbrev Table (K : Type) (n : ℕ) := Word n → K

variable {n : ℕ} {K : Type} [Field K]

def push (i : D) (x : Word n) : Word (n+1) := Fin.cons i x
def drop (x : Word (n+1)) : Word n := fun i => x i.succ
def turn (d : Word n) : Word n := fun i => (d i).rev
def cost (d : Word n) : ℕ := ∑ i, (d i).val

@[simp] lemma push_zero (i : D) (x : Word n) : push i x 0 = i := Fin.cons_zero _ _
@[simp] lemma push_succ (i : D) (x : Word n) (j : Fin n) :
    push i x j.succ = x j := Fin.cons_succ _ _ _
@[simp] lemma drop_push (i : D) (x : Word n) : drop (push i x) = x :=
  funext fun _ => push_succ _ _ _
@[simp] lemma recover (d : Word (n+1)) : push (d 0) (drop d) = d := Fin.cons_self_tail d
@[simp] lemma turn_turn (d : Word n) : turn (turn d) = d := funext fun _ => Fin.rev_rev _
@[simp] lemma cost_push (i : D) (d : Word n) : cost (push i d) = i.val + cost d := by
  simp only [cost, Fin.sum_univ_succ, push_zero, push_succ]

lemma turn_cost (d : Word n) : cost d + cost (turn d) = 2*n := by
  rw [cost, cost, ← Finset.sum_add_distrib]
  have he : ∀ i, (d i).val + (turn d i).val = 2 := by
    intro i
    rw [turn, Fin.val_rev]
    omega
  simp [he, mul_comm]

lemma cost_le (d : Word n) : cost d ≤ 2*n := by have := turn_cost d; omega

lemma sum_push {A : Type} [AddCommMonoid A] (f : Word (n+1) → A) :
    (∑ x, f x) = ∑ a : D, ∑ y : Word n, f (push a y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) fun _ => D), Fintype.sum_prod_type]
  rfl

lemma word_cases {P : Word (n+1) → Prop} (h : ∀ a : D, ∀ y : Word n, P (push a y))
    (x : Word (n+1)) : P x := recover x ▸ h (x 0) (drop x)

structure Palette (K : Type) [Field K] where
  c : D → K
  injective : Function.Injective c
  nz : ∀ i, c i ≠ 0
  onto : ∀ b : K, b ≠ 0 → ∃ i, c i = b
  two : (2 : K) = 0
  cube : ∀ i, c i ^ 3 = 1

namespace Palette
variable (p : Palette K)

include p in
lemma twice (a : K) : a+a = 0 := by rw [← two_mul, p.two, zero_mul]
include p in
lemma neg_eq (a : K) : -a = a := neg_eq_of_add_eq_zero_right (p.twice a)
include p in
lemma add_zero_iff (a b : K) : a+b = 0 ↔ a=b := by
  rw [← sub_neg_eq_add, p.neg_eq, sub_eq_zero]

lemma sum_c : (∑ i, p.c i) = 0 := by
  rw [Fin.sum_univ_three]
  have h : p.c 0 + p.c 1 ≠ 0 := fun h => (by decide : (0:D) ≠ 1)
    (p.injective ((p.add_zero_iff _ _).mp h))
  obtain ⟨j,hj⟩ := p.onto _ h
  have h0 : j ≠ 0 := by
    rintro rfl
    exact p.nz 1 (add_left_cancel (hj.symm.trans (add_zero _).symm))
  have h1 : j ≠ 1 := by
    rintro rfl
    rw [add_comm] at hj
    exact p.nz 0 (add_left_cancel (hj.symm.trans (add_zero _).symm))
  have h2 : j = 2 := by fin_cases j <;> first | rfl | exact False.elim (h0 rfl) | exact False.elim (h1 rfl)
  rw [← hj, h2, p.twice]

lemma sum_c_sq : (∑ i, p.c i ^ 2) = 0 := by
  have h (x y : K) : (x+y)^2 = x^2+y^2 := by rw [add_sq, p.two]; ring
  have he := congrArg (fun x : K => x^2) p.sum_c
  simpa only [Fin.sum_univ_three, h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] using he

def charge (x : Word n) := ∑ i, p.c (x i)
def mark (d x : Word n) := ∏ i, p.c (x i) ^ (d i).val
def twist (x : Word n) := ∏ i, p.c (x i)
def moment (f : Table K n) (d : Word n) := ∑ x, f x * p.mark d x
def eval (f : Table K n) (x : Word n) := ∑ d, f d * p.mark d x

@[simp] lemma charge_push (a : D) (x : Word n) :
    p.charge (push a x) = p.c a + p.charge x := by
  simp only [charge, Fin.sum_univ_succ, push_zero, push_succ]

@[simp] lemma mark_push (a b : D) (d x : Word n) :
    p.mark (push a d) (push b x) = p.c b ^ a.val * p.mark d x := by
  simp only [mark, Fin.prod_univ_succ, push_zero, push_succ]

lemma twist_ne (x : Word n) : p.twist x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => p.nz _)

lemma mark_ne (d x : Word n) : p.mark d x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (p.nz _))

end Palette

def four {F : Type} [Field F] [Fintype F] [CharP F 2] (h : Fintype.card F = 4) : Palette F := by
  classical
  let e : D ≃ Fˣ := Fintype.equivOfCardEq (by
    rw [Fintype.card_units, h]
    exact Fintype.card_fin _)
  refine ⟨fun i => (e i : F), fun _ _ hi => e.injective (Units.ext hi),
    fun i => (e i).ne_zero, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨e.symm (Units.mk0 x hx), ?_⟩
    rw [e.apply_symm_apply]
    rfl
  · simpa using (CharP.cast_eq_zero F 2)
  · intro i
    have hpow := FiniteField.pow_card_sub_one_eq_one _ (e i).ne_zero
    rw [h] at hpow
    exact hpow

abbrev F4 := GaloisField 2 2

def standard : Palette F4 := by
  classical
  letI : Fintype F4 := Fintype.ofFinite _
  exact four (by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide))

end Xinghan.Boundary
