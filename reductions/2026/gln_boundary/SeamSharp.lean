import SeamBound

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

open Classical in
/-- A balanced table with a nonzero entry at every admissible word. -/
def fullTwist (x : Word n) : K := if p.charge x = 0 then p.twist x else 0

lemma fullTwist_exact : p.Exact (p.fullTwist (n := n)) := by
  intro x hx
  simp [fullTwist,hx]

lemma fullTwist_on {x : Word n} (h : p.charge x = 0) : p.fullTwist x ≠ 0 := by
  simpa [fullTwist,h] using p.twist_ne x

lemma any_word (n : ℕ) : ∃ x : Word (n+2), p.charge x = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    change (∑ _ : Fin 2, p.c 0) = 0
    rw [Fin.sum_univ_two, p.twice]
  | one =>
    exact ⟨fun i => i, p.sum_c⟩
  | more n h _ =>
    obtain ⟨x,hx⟩ := h
    exact ⟨push 0 (push 0 x), by simp only [charge_push,hx,add_zero,p.twice]⟩

lemma twist_vanish (d : Word n) (hd : cost d < 2*n) :
    p.moment p.twist d = 0 := by
  let z : Word n := fun _ => 0
  have he : z ≠ turn d := by
    intro h
    have hh := turn_cost d
    rw [← h, show cost z = 0 by simp [z,cost]] at hh
    omega
  have h := p.orthogonal z (turn d)
  rw [turn_turn, ite_eq_right he] at h
  simpa [moment,mark,z] using h

lemma fullTwist_low (d : Word n) (hd : cost d < 2*n-3) :
    p.moment p.fullTwist d = 0 := by
  have hp : Down (fun c => c < 2*n) := fun _ _ h le _ => le.trans_lt h
  have he := p.lift_zero hp p.twist p.twist_vanish 3 d (by omega)
  have hw (x : Word n) : p.fullTwist x * p.mark d x =
      p.twist x * p.mark d x + p.twist x * (p.charge x ^ 3 * p.mark d x) := by
    by_cases h : p.charge x = 0
    · simp [fullTwist,h]
    obtain ⟨a,ha⟩ := p.onto _ h
    rw [fullTwist, ite_eq_right h, ← ha, p.cube, one_mul, p.twice, zero_mul]
  rw [moment]
  simp only [hw, Finset.sum_add_distrib, he, add_zero]
  exact p.twist_vanish _ (by omega)

lemma fullTwist_top (n : ℕ) : p.moment p.fullTwist (summit (n+1)) ≠ 0 := by
  obtain ⟨x,hx⟩ := p.any_word (n+1)
  obtain ⟨d,hk,_,hd⟩ := (p.find (n := n+3) (by omega) p.fullTwist_exact).mp
    ⟨x,p.fullTwist_on hx⟩
  have ht := top_word d hk (le_of_not_gt fun h => hd (p.fullTwist_low d h))
  rwa [← ht]

lemma moment_sub (f g : Table K n) (a : K) (d : Word n) :
    p.moment (fun x => f x - a * g x) d = p.moment f d - a * p.moment g d := by
  simp only [moment, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

lemma classify_high (f : Table K (n+3)) (hf : p.Exact f)
    (h : ∀ d, keep d → cost d < 2*(n+3)-3 → p.moment f d = 0) :
    ∃ a : K, ∀ x, f x = a * p.fullTwist x := by
  let a := p.moment f (summit (n+1)) / p.moment p.fullTwist (summit (n+1))
  refine ⟨a, ?_⟩
  have hg : p.Exact (fun x => f x - a * p.fullTwist x) := by
    intro x hx
    simp only [hf x hx, p.fullTwist_exact x hx, mul_zero, sub_zero]
  have hh (d : Word (n+3)) (hd : keep d) :
      p.moment (fun x => f x - a * p.fullTwist x) d = 0 := by
    rw [p.moment_sub]
    rcases lt_or_ge (cost d) (2*(n+3)-3) with hlt|hle
    · rw [h d hd hlt, p.fullTwist_low d hlt, mul_zero, sub_zero]
    · rw [top_word d hd hle]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (p.fullTwist_top n)).symm
  exact fun x => sub_eq_zero.mp (p.complete hg hh x)

theorem missing_profile (hn : 3 ≤ n) (f : Table K n) (hf : p.Exact f)
    (hnz : ∃ x, f x ≠ 0) (hm : ∃ y, p.charge y = 0 ∧ f y = 0) :
    ∃ d, keep d ∧ cost d < 2*n-3 ∧ p.moment f d ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_contra! h
  obtain ⟨a,ha⟩ := p.classify_high f hf h
  obtain ⟨y,hy,hz⟩ := hm
  have he := (mul_eq_zero.mp ((ha y).symm.trans hz)).resolve_right (p.fullTwist_on hy)
  obtain ⟨x,hx⟩ := hnz
  exact hx (by rw [ha, he, zero_mul])

end Palette
end Xinghan.Boundary
