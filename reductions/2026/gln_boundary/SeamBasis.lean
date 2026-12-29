import SeamDual
import SeamLift

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-!
  Two simultaneous statements, with no bound on the number of ports.
  One prunes measurements from below. Its dual prunes relations from above.
  A cost test can also be restricted to a single congruence class modulo three.
-/

def keep : {n : ℕ} → Word n → Prop
  | 0, _ => True
  | n+1, d => d 0 = 0 ∧ ¬keep (n := n) (turn (drop d))

variable {n : ℕ}

lemma keep_push (a : D) (d : Word n) : keep (push a d) ↔ a = 0 ∧ ¬keep (turn d) := by
  rw [keep, push_zero, drop_push]

lemma keep_iff (d : Word (n+1)) : keep d ↔ d 0 = 0 ∧ ¬keep (turn (drop d)) := by rw [keep]

namespace Palette
variable {K : Type} [Field K] (p : Palette K)

def Detect (n : ℕ) : Prop :=
  ∀ (P : ℕ → Prop), Down P → ∀ f : Table K n, p.Exact f →
    (∀ d, keep d → P (cost d) → p.moment f d = 0) →
      ∀ d, P (cost d) → p.moment f d = 0

def Independent (n : ℕ) : Prop :=
  ∀ (Q : ℕ → Prop), Up Q → ∀ c : Table K n,
    (∀ x, p.charge x = 0 → p.eval c x = 0) →
    (∀ d, ¬keep d → Q (cost d) → c d = 0) →
      ∀ d, Q (cost d) → c d = 0

lemma detect_step (ih : p.Independent n) : p.Detect (n+1) := by
  intro P hp f hf hz
  let g := pushed f
  let c := fun d => p.moment g (turn d)
  have hs : ∀ x, p.charge x = 0 → p.eval c x = 0 := by
    intro x hx
    have he : p.twist x * p.eval c x = g x := p.invert g x
    rw [show g x = 0 from p.pushed_zero hf x hx] at he
    exact (mul_eq_zero.mp he).resolve_left (p.twist_ne x)
  have he : ∀ d : Word n, ¬keep d → (P (2*n - cost d) ∨ 2*n < cost d) → c d = 0 := by
    intro d hd h
    have h' : P (cost (turn d)) := by
      have eq : 2*n-cost d = cost (turn d) := by have := turn_cost d; omega
      rw [← eq]
      exact h.resolve_right (not_lt.mpr (cost_le d))
    have hk : keep (push 0 (turn d)) := by simp [keep_push,hd]
    have hm := hz _ hk (by simpa only [cost_push, Fin.val_zero, zero_add] using h')
    rw [p.pushed_plain hf] at hm
    exact hm
  have hi := ih _ (hp.raise (2*n)) c hs he
  have hg : ∀ d : Word n, P (cost d) → p.moment g d = 0 := by
    intro d hd
    have h := hi (turn d) (Or.inl (by rwa [show 2*n-cost (turn d) = cost d by
      have := turn_cost d; omega]))
    simpa only [c, turn_turn] using h
  apply word_cases
  intro a d hd
  rw [p.pushed_moment hf]
  rw [cost_push] at hd
  exact p.lift_zero hp g hg _ _ hd

lemma paired_high {Q : ℕ → Prop} (hq : Up Q) (d : Word (n+1)) (t : Word n)
    (ht : Q (cost (turn t))) (hd : ¬Q (cost d)) :
    (∑ y, (p.twist y * p.mark t y) *
      (p.charge y ^ (d 0).val * p.mark (drop d) y)) = 0 := by
  have hz : ∀ b, ¬Q (cost b) →
      p.moment (fun y => p.twist y * p.mark t y) b = 0 := by
    intro b hb
    have hne : t ≠ turn b := by
      rintro rfl
      rw [turn_turn] at ht
      exact hb ht
    have h := p.orthogonal t (turn b)
    rw [turn_turn, ite_eq_right hne] at h
    exact h
  exact p.lift_zero hq.complement _ hz _ _ (by rwa [← cost_push, recover])

lemma restrict_moment {Q : ℕ → Prop} (hq : Up Q) (c : Table K (n+1))
    (hz : ∀ d, ¬keep d → Q (cost d) → c d = 0)
    (t : Word n) (ht : Q (cost (turn t))) :
    p.moment (fun y => p.twist y * p.restricted c y) t = c (push 0 (turn t)) := by
  have he : p.moment (fun y => p.twist y * p.restricted c y) t =
      ∑ d, c d * (∑ y, (p.twist y * p.mark t y) *
        (p.charge y ^ (d 0).val * p.mark (drop d) y)) := by
    simp only [moment, restricted, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, Fintype.sum_eq_single (push 0 (turn t))]
  · simp only [push_zero, drop_push, Fin.val_zero, pow_zero, one_mul,
      p.orthogonal, ite_true, mul_one]
  intro d hd
  by_cases h : Q (cost d)
  · by_cases hk : keep d
    · have h0 := (keep_iff d).mp hk
      have hn : t ≠ turn (drop d) := by
        intro hx
        rw [hx, turn_turn, ← h0.1, recover] at hd
        exact hd rfl
      simp only [h0.1, Fin.val_zero, pow_zero, one_mul]
      have h' := p.orthogonal t (turn (drop d))
      rw [turn_turn, ite_eq_right hn] at h'
      rw [h', mul_zero]
    · rw [hz d hk h, zero_mul]
  · rw [p.paired_high hq d t ht h, mul_zero]

lemma independent_step (ih : p.Detect n) : p.Independent (n+1) := by
  intro Q hq c hc hz
  let f : Table K n := fun y => p.twist y * p.restricted c y
  have hf : p.Exact f := p.in_restriction c hc
  let P := fun a => Q (2*n-a) ∧ a ≤ 2*n
  have he (t : Word n) : 2*n-cost t = cost (turn t) := by have := turn_cost t; omega
  have hz' : ∀ t, keep t → P (cost t) → p.moment f t = 0 := by
    intro t hk ht
    have ht' : Q (cost (turn t)) := (he t) ▸ ht.1
    exact (p.restrict_moment hq c hz t ht').trans
      (hz _ (by simp [keep_push, hk]) (by simpa using ht'))
  have hi := ih P (hq.lower (2*n)) f hf hz'
  intro d hd
  by_cases hk : keep d
  · have h0 := ((keep_iff d).mp hk).1
    have hds : cost d = cost (drop d) := by
      have := cost_push (d 0) (drop d)
      rw [recover, h0] at this
      simpa using this
    rw [hds] at hd
    have hq' : Q (cost (turn (turn (drop d)))) := by simpa using hd
    have h := hi (turn (drop d)) ⟨by rw [he]; exact hq', cost_le _⟩
    have hh := (p.restrict_moment hq c hz _ hq').symm.trans h
    rw [turn_turn, ← h0, recover] at hh
    exact hh
  exact hz d hk hd

theorem two_directions (n : ℕ) : p.Detect n ∧ p.Independent n := by
  induction n with
  | zero =>
    constructor
    · intro P _ f _ h d hd
      exact h d (by rw [keep]; trivial) hd
    · intro _ _ c hc _ d _
      have h := hc d (by simp [charge])
      simp only [eval, Fintype.sum_unique, mark, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one] at h
      exact (congrArg c (Subsingleton.elim d _)).trans h
  | succ n ih => exact ⟨p.detect_step ih.2, p.independent_step ih.1⟩

end Palette
end Xinghan.Boundary
