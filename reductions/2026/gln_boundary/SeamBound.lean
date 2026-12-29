import SeamBasis

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! Uniform dot bounds, including the unique retained word at the very top. -/

variable {n : ℕ}

lemma cheap_front (d : Word (n+1)) (h : cost d ≤ 1) : d 0 ≠ 2 := by
  have he := cost_push (d 0) (drop d)
  rw [recover] at he
  intro e
  rw [e] at he
  change cost d = 2 + cost (drop d) at he
  omega

lemma cheap_keep (d : Word (n+2)) (h : cost d ≤ 1) : keep d ↔ d 0 = 0 := by
  rw [keep_iff]
  exact and_iff_left_of_imp fun _ h' => cheap_front (drop d)
    (by have he := cost_push (d 0) (drop d); rw [recover] at he; omega)
    (by
      have hz := ((keep_iff _).mp h').1
      change (drop d 0).rev = 0 at hz
      rw [← Fin.rev_rev (drop d 0), hz]
      rfl)

lemma cost_zero (d : Word n) (h : cost d = 0) : d = fun _ => 0 := by
  funext i
  have he : (d i).val ≤ cost d :=
    Finset.single_le_sum (f := fun j => (d j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Fin.ext (by simp; omega)

def summit (n : ℕ) : Word (n+2) := push 0 (push 1 (fun _ => 2))

lemma keep_summit (n : ℕ) : keep (summit n) := by
  rw [summit, keep_push]
  refine ⟨rfl, fun h => ?_⟩
  have hh := ((keep_iff _).mp h).1
  simp only [turn, push_zero] at hh
  exact (by decide : (1 : D).rev ≠ 0) hh

lemma summit_cost (n : ℕ) : cost (summit n) = 2*(n+2) - 3 := by
  simp [summit, cost_push, show cost (fun _ : Fin n => (2 : D)) = n*2 by simp [cost]]
  omega

lemma top_word (d : Word (n+3)) (hk : keep d) (ha : 2*(n+3)-3 ≤ cost d) :
    d = summit (n+1) := by
  have hd := (keep_iff d).mp hk
  have he := cost_push (d 0) (drop d)
  rw [recover, hd.1, Fin.val_zero] at he
  let t := turn (drop d)
  have ht : cost t ≤ 1 := by
    dsimp only [t]
    have := turn_cost (drop d)
    omega
  have h0 : t 0 ≠ 0 := fun h0 => hd.2 ((cheap_keep t ht).mpr h0)
  have h1 : t 0 = 1 := by
    exact (by decide : ∀ a : D, a ≠ 0 → a ≠ 2 → a = 1) _ h0 (cheap_front t ht)
  have he' := cost_push (t 0) (drop t)
  rw [recover, h1, Fin.val_one] at he'
  have ht' : t = push 1 (fun _ => 0) := by
    conv => lhs; rw [← recover t]
    rw [h1, cost_zero _ (by omega : cost (drop t) = 0)]
  have hd' : drop d = push 1 (fun _ => 2) := by
    have h := congrArg turn ht'
    dsimp only [t] at h
    rw [turn_turn] at h
    rw [h]
    funext i
    cases i using Fin.cases with
    | zero => simp only [turn, push_zero]; rfl
    | succ i => simp only [turn, push_succ]; rfl
  conv => lhs; rw [← recover d]
  rw [hd.1, hd']
  rfl

lemma keep_cost (hn : 3 ≤ n) (d : Word n) (hk : keep d) : cost d ≤ 2*n-3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_contra! h
  rw [top_word d hk h.le, summit_cost] at h
  omega

namespace Palette
variable {K : Type} [Field K] (p : Palette K)

lemma complete {f : Table K n} (hf : p.Exact f)
    (h : ∀ d, keep d → p.moment f d = 0) : ∀ x, f x = 0 := by
  apply p.all_zero
  exact fun d => (p.two_directions n).1 (fun _ => True) (fun _ _ _ _ _ => trivial)
    f hf (fun e he _ => h e he) d trivial

theorem prune {f : Table K n} (hf : p.Exact f) (d : Word n) (hd : p.moment f d ≠ 0) :
    ∃ e, keep e ∧ cost e ≤ cost d ∧ cost e % 3 = cost d % 3 ∧ p.moment f e ≠ 0 := by
  by_contra! h
  apply hd
  exact (p.two_directions n).1 (fun i => i ≤ cost d ∧ i % 3 = cost d % 3)
    (fun _ _ h le eq => ⟨le.trans h.1, eq.trans h.2⟩)
    f hf (fun e he hc => h e he hc.1 hc.2) d ⟨le_rfl, rfl⟩

theorem find (hn : 3 ≤ n) {f : Table K n} (hf : p.Exact f) :
    (∃ x, f x ≠ 0) ↔ ∃ d, keep d ∧ cost d ≤ 2*n-3 ∧ p.moment f d ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩
    by_contra! h
    exact hx (p.complete hf (fun d hk => h d hk (keep_cost hn d hk)) x)
  · rintro ⟨d,_,_,hd⟩
    by_contra! h
    exact hd (by simp [moment,h])

/-- The same boundary word must work on both sides of the seam. -/
theorem glue (hn : 3 ≤ n) (l r : Table K n) (hl : p.Exact l) :
    (∃ x, l x ≠ 0 ∧ r x ≠ 0) ↔
    ∃ d, keep d ∧ cost d ≤ 2*n-3 ∧ p.moment (fun x => l x * r x) d ≠ 0 := by
  have hf : p.Exact (fun x => l x * r x) := fun x hx => by dsimp only; rw [hl x hx, zero_mul]
  simpa only [ne_eq, mul_eq_zero, not_or] using p.find hn hf

end Palette
end Xinghan.Boundary
