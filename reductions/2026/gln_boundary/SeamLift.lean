import SeamWords

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

variable {n : ℕ}

def Down (P : ℕ → Prop) : Prop := ∀ ⦃a b⦄, P b → a ≤ b → a % 3 = b % 3 → P a
def Up (P : ℕ → Prop) : Prop := ∀ ⦃a b⦄, P a → a ≤ b → a % 3 = b % 3 → P b

lemma Down.raise {P : ℕ → Prop} (h : Down P) (k : ℕ) : Up (fun a => P (k-a) ∨ k < a) := by
  intro a b ha hab eq
  rcases ha with ha|ha
  · by_cases hb : k < b
    · exact Or.inr hb
    exact Or.inl (h ha (by omega) (by omega))
  · exact Or.inr (by omega)

lemma Up.lower {P : ℕ → Prop} (h : Up P) (k : ℕ) : Down (fun a => P (k-a) ∧ a ≤ k) := by
  intro a b hb hab eq
  exact ⟨h hb.1 (by omega) (by omega),hab.trans hb.2⟩

lemma Up.complement {P : ℕ → Prop} (h : Up P) : Down (fun a => ¬P a) :=
  fun _ _ hb hab eq ha => hb (h ha hab eq)

def bump (d : Word n) (i : Fin n) := Function.update d i (d i + 1)

lemma cost_bump (d : Word n) (i : Fin n) :
    cost (bump d i) ≤ cost d + 1 ∧ cost (bump d i) % 3 = (cost d + 1) % 3 := by
  classical
  have off : (∑ j ∈ Finset.univ.erase i, (bump d i j).val) =
      ∑ j ∈ Finset.univ.erase i, (d j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [bump, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold cost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), off,
    ← Finset.add_sum_erase _ (fun j => (d j).val) (Finset.mem_univ i)]
  simp only [bump, Function.update_self, Fin.val_add, Fin.val_one]
  have := (d i).isLt
  omega

namespace Palette
variable {K : Type} [Field K] (p : Palette K)

lemma mark_bump (d x : Word n) (i : Fin n) :
    p.mark (bump d i) x = p.c (x i) * p.mark d x := by
  have off : (∏ j ∈ Finset.univ.erase i, p.c (x j) ^ (bump d i j).val) =
      ∏ j ∈ Finset.univ.erase i, p.c (x j) ^ (d j).val := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [bump, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have he (a : D) : p.c (x i) ^ (a + 1 : D).val = p.c (x i) * p.c (x i) ^ a.val := by
    fin_cases a
    · exact (pow_one _).trans (by rw [pow_zero, mul_one])
    · exact (sq _).trans (by rw [pow_one])
    · change p.c (x i) ^ 0 = p.c (x i) * p.c (x i)^2
      rw [pow_zero, ← pow_succ', p.cube]
  unfold mark
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), off,
    ← Finset.mul_prod_erase _ (fun j => p.c (x j) ^ (d j).val) (Finset.mem_univ i)]
  rw [bump, Function.update_self, he, mul_assoc]

lemma lift_zero {P : ℕ → Prop} (hp : Down P) (f : Table K n)
    (hf : ∀ d, P (cost d) → p.moment f d = 0) (r : ℕ) (d : Word n)
    (h : P (r + cost d)) :
    (∑ y, f y * (p.charge y ^ r * p.mark d y)) = 0 := by
  induction r generalizing d with
  | zero =>
    rw [zero_add] at h
    simpa only [pow_zero, one_mul, moment] using hf d h
  | succ r ih =>
    have step (y : Word n) : f y * (p.charge y ^ (r+1) * p.mark d y) =
        ∑ i, f y * (p.charge y ^ r * p.mark (bump d i) y) := by
      simp only [p.mark_bump, pow_succ, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    simp only [step]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hi := cost_bump d i
    exact ih _ (hp h (by omega) (by omega))

def pushed (g : Table K (n+1)) (x : Word n) := ∑ a, g (push a x)
def restricted (p : Palette K) (c : Table K (n+1)) (x : Word n) :=
  ∑ d, c d * (p.charge x ^ (d 0).val * p.mark (drop d) x)

def Exact (f : Table K n) : Prop := ∀ x, p.charge x ≠ 0 → f x = 0

lemma pushed_zero {f : Table K (n+1)} (hf : p.Exact f) (x : Word n) (h : p.charge x = 0) :
    pushed f x = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact hf _ (by rw [charge_push, h, add_zero]; exact p.nz _)

lemma pushed_moment {f : Table K (n+1)} (hf : p.Exact f) (a : D) (d : Word n) :
    p.moment f (push a d) =
      ∑ y, pushed f y * (p.charge y ^ a.val * p.mark d y) := by
  rw [moment, sum_push, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [pushed, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hx : p.charge (push b y) = 0
  · rw [charge_push, p.add_zero_iff] at hx
    rw [mark_push, hx]
  · rw [hf _ hx, zero_mul, zero_mul]

lemma pushed_plain {f : Table K (n+1)} (hf : p.Exact f) (d : Word n) :
    p.moment f (push 0 d) = p.moment (pushed f) d := by
  rw [p.pushed_moment hf]
  simp [moment]

lemma restricted_eq (c : Table K (n+1)) (x : Word n) (a : D) (h : p.c a = p.charge x) :
    p.restricted c x = p.eval c (push a x) := by
  refine Finset.sum_congr rfl fun d _ => ?_
  have h' := p.mark_push (d 0) a (drop d) x
  rw [recover, h] at h'
  rw [h']

lemma in_restriction (c : Table K (n+1))
    (h : ∀ x, p.charge x = 0 → p.eval c x = 0) :
    p.Exact (fun y => p.twist y * p.restricted c y) := by
  intro y hy
  obtain ⟨a, ha⟩ := p.onto _ hy
  dsimp only
  rw [p.restricted_eq _ _ _ ha, h (push a y) (by rw [charge_push,ha,p.twice]), mul_zero]

end Palette
end Xinghan.Boundary
