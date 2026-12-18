import MarkovPaths
import CountTest

/-!
Comparison of two resources with the same Markov support. A one-stage
device reserves a label alphabet before seeing the next sign. An endpoint
device covers the image of the actual composition when the word is known.
The maximum is taken only over words of positive probability.
-/

open Seventh.Path
noncomputable section
namespace Eighth.Reserve

def one (A B : ℝ) (b : Bool) : ℝ := if b then A else B

def cost (A B : ℝ) : (n : ℕ) → Bool → Tail n → ℝ
  | 0, b, _ => one A B b
  | n+1, b, u => one A B b * cost A B n (u 0) (Fin.tail u)

def loads (A B p q : ℝ) (n : ℕ) : Set ℝ :=
  {v | ∃ a : Word n, 0 < fullWeight p q n a ∧ cost A B n a.1 a.2 = v}

def next (A B p q : ℝ) (b : Bool) : Set ℝ :=
  {v | ∃ c : Bool, 0 < transition p q b c ∧ one A B c = v}

variable {A B C p q : ℝ}

theorem forced (A B q : ℝ) : IsGreatest (next A B 0 q true) B := by
  refine ⟨⟨false,by simp [transition],rfl⟩,?_⟩
  rintro v ⟨c,hc,rfl⟩
  cases c
  · exact le_rfl
  · simp [transition] at hc

theorem optional (hBA : B < A) (hQ : q < 1) :
    IsGreatest (next A B 0 q false) A := by
  refine ⟨⟨true,by simpa [transition] using sub_pos.mpr hQ,rfl⟩,?_⟩
  rintro v ⟨c,_,rfl⟩
  cases c
  · exact hBA.le
  · exact le_rfl

/-- Stationary probability of a positive previous sign for p=0. -/
def stationary (q : ℝ) := (1-q)/(2-q)

theorem stationary_law (hQ : q < 1) :
    0 < stationary q ∧ stationary q < 1 ∧
    stationary q * transition 0 q true true +
      (1-stationary q) * transition 0 q false true = stationary q := by
  have h : 0 < 2-q := by linarith
  unfold stationary
  refine ⟨div_pos (sub_pos.mpr hQ) h,(div_lt_one h).mpr (by linarith),?_⟩
  simp [transition]
  field_simp
  ring

theorem stationary_cost (hq : 0 < q) (hQ : q < 1) (hAC : C < A)
    (h : A+B = 2*C) :
    stationary q * B + (1-stationary q) * A = C + q*(A-C)/(2-q) ∧
    C < stationary q * B + (1-stationary q) * A := by
  have hd : 0 < 2-q := by linarith
  have e : stationary q * B + (1-stationary q) * A = C + q*(A-C)/(2-q) := by
    rw [show B = 2*C-A by linarith,stationary]
    field_simp
    ring
  refine ⟨e,?_⟩
  rw [e]
  exact lt_add_of_pos_right C (div_pos (mul_pos hq (sub_pos.mpr hAC)) hd)

private theorem one_ge (hb : 0 < B) (hba : B ≤ A) (b : Bool) : 0 ≤ one A B b := by
  cases b
  · exact hb.le
  · exact (hb.trans_le hba).le

private theorem block_bound (hb : 0 < B) (hba : B ≤ A)
    {b c : Bool} (hc : transition 0 q b c ≠ 0) : one A B b * one A B c ≤ A*B := by
  cases b <;> cases c
  · exact mul_le_mul_of_nonneg_right hba hb.le
  · exact le_of_eq (mul_comm B A)
  · exact le_rfl
  · simp [transition] at hc

private theorem blocks_bound (hb : 0 < B) (hba : B ≤ A)
    (n : ℕ) (b : Bool) (u : Tail (2*n+1)) (hu : weight 0 q (2*n+1) b u ≠ 0) :
    cost A B (2*n+1) b u ≤ (A*B)^(n+1) := by
  induction n generalizing b with
  | zero =>
    rw [weight] at hu
    rw [pow_one]
    exact block_bound hb hba (left_ne_zero_of_mul hu)
  | succ n ih =>
    change weight 0 q (2*n+1+2) b u ≠ 0 at hu
    rw [weight,weight] at hu
    have h₁ := block_bound hb hba (left_ne_zero_of_mul hu)
    have h₂ := ih _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul hu))
    change cost A B (2*n+1+2) b u ≤ _
    rw [cost,cost,← mul_assoc,pow_succ' _ (n+1)]
    exact (mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (one_ge hb hba _) (one_ge hb hba _))).trans
      (mul_le_mul_of_nonneg_right h₁ (pow_nonneg (mul_nonneg (hb.trans_le hba).le hb.le) _))

private theorem blocks_attain (A B : ℝ) (hQ : q < 1) (n : ℕ) :
    ∃ u : Tail (2*n+1), 0 < weight 0 q (2*n+1) true u ∧
      cost A B (2*n+1) true u = (A*B)^(n+1) := by
  induction n with
  | zero =>
    refine ⟨fun _ => false,?_,?_⟩
    · simp [weight, transition]
    · simp [cost,one]
  | succ n ih =>
    obtain ⟨u,h₁,h₂⟩ := ih
    let v : Tail (2*n+1+2) := Fin.cons false (Fin.cons true u)
    refine ⟨v,?_,?_⟩
    · change 0 < weight 0 q (2*n+1+2) true v
      rw [weight,weight]
      simp only [v,Fin.cons_zero,Fin.tail_cons,transition,ite_true,Bool.false_eq_true,
        ite_false,sub_zero,one_mul]
      exact mul_pos (sub_pos.mpr hQ) h₁
    · change cost A B (2*n+1+2) true v = _
      rw [cost,cost]
      simp only [v,Fin.cons_zero,Fin.tail_cons,h₂,one,ite_true,Bool.false_eq_true,ite_false]
      rw [← mul_assoc,pow_succ' _ (n+1)]

theorem endpoint_peak (hb : 0 < B) (hba : B ≤ A) (hQ : q < 1) (n : ℕ) :
    IsGreatest (loads A B 0 q (2*n+1)) ((A*B)^(n+1)) := by
  obtain ⟨u,hu,e⟩ := blocks_attain A B hQ n
  refine ⟨⟨(true,u),mul_pos (by norm_num : (0:ℝ) < 1/2) hu,e⟩,?_⟩
  rintro v ⟨a,ha,rfl⟩
  exact blocks_bound hb hba n a.1 a.2 (right_ne_zero_of_mul ha.ne')


theorem peak_order (hb : 0 < B) (hbc : B < C) (hca : C < A)
    (h : A+B = 2*C) (hq : 0 < q) (hQ : q < 1) (n : ℕ) :
    C < stationary q * B + (1-stationary q) * A ∧
    IsGreatest (loads A B 0 q (2*n+1)) ((A*B)^(n+1)) ∧
    IsGreatest (loads C C 0 q (2*n+1)) ((C*C)^(n+1)) ∧
    (A*B)^(n+1) < (C*C)^(n+1) := by
  have hc := hb.trans hbc
  have ha := hc.trans hca
  have he : A*B < C*C := by
    rw [show B = 2*C-A by linarith]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hca)]
  exact ⟨(stationary_cost hq hQ hca h).2, endpoint_peak hb (hbc.trans hca).le hQ n,
    endpoint_peak hc le_rfl hQ n, pow_lt_pow_left₀ he (mul_nonneg ha.le hb.le) (Nat.succ_ne_zero n)⟩

/-- Fair start. At the third decision the previous sign is positive with
probability (1-q)/2, so the expected one-stage reserve is already higher. -/
theorem third_decision (hq : 0 < q) (hca : C < A) (h : A+B = 2*C) :
    C < (1-q)/2 * B + (1-(1-q)/2) * A := by
  rw [show B = 2*C-A by linarith]
  nlinarith [mul_pos hq (sub_pos.mpr hca)]

private theorem upper (hb : 0 < B) (hba : B ≤ A) (n : ℕ) (b : Bool) (u : Tail n) :
    cost A B n b u ≤ A^(n+1) := by
  have le (c : Bool) : one A B c ≤ A := by cases c; exact hba; exact le_rfl
  induction n generalizing b with
  | zero => rw [pow_one]; exact le _
  | succ n ih =>
    rw [cost,pow_succ' _ (n+1)]
    exact (mul_le_mul_of_nonneg_left (ih _ _) (one_ge hb hba _)).trans
      (mul_le_mul_of_nonneg_right (le _) (pow_nonneg (hb.trans_le hba).le _))

private theorem all_plus (A B p q : ℝ) (n : ℕ) :
    weight p q n true (fun _ => true) = p^n ∧ cost A B n true (fun _ => true) = A^(n+1) := by
  induction n with
  | zero => simp [weight,cost,one]
  | succ n ih =>
    rw [weight,cost]
    change p * weight p q n true (fun _ => true) = p^(n+1) ∧
      A * cost A B n true (fun _ => true) = A^(n+1+1)
    rw [ih.1,ih.2,pow_succ' p n,pow_succ' A (n+1)]
    exact ⟨rfl,rfl⟩

theorem positive_peak (hb : 0 < B) (hba : B ≤ A) (hp : 0 < p) (q : ℝ) (n : ℕ) :
    IsGreatest (loads A B p q n) (A^(n+1)) := by
  obtain ⟨hwt,e⟩ := all_plus A B p q n
  have h : 0 < weight p q n true (fun _ => true) := hwt.symm ▸ pow_pos hp _
  refine ⟨⟨(true,fun _ => true),mul_pos (by norm_num : (0:ℝ) < 1/2) h,e⟩,?_⟩
  rintro v ⟨a,_,rfl⟩
  exact upper hb hba n a.1 a.2

open Fourth Sixth.Response Seventh.Turn

/-- The cardinality of the quotient by the image of a composition is multiplicative.
For a rank drop the sentinel zero convention is preserved. -/
theorem count_comp (U V : Op) : count (U * V) = count U * count V := by
  have hd : det (U * V) = det U * det V := by
    unfold det
    have e (x : Site) : (U*V) x = U (V x) := rfl
    rw [e,e,columns U (V (1,0)),columns U (V (0,1))]
    simp
    ring
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,count_exact,count_exact,count_exact,hd,abs_mul]

def act (U V : Op) (b : Bool) : Op := if b then U else V

/-- Earlier operations are applied first, so the tail multiplies on the left. -/
def compose (U V : Op) : (n : ℕ) → Bool → Tail n → Op
  | 0, b, _ => act U V b
  | n+1, b, u => compose U V n (u 0) (Fin.tail u) * act U V b

theorem cost_eq_count (U V : Op) (n : ℕ) (b : Bool) (u : Tail n) :
    cost (count U) (count V) n b u = (count (compose U V n b u) : ℝ) := by
  have e (c : Bool) : one (count U) (count V) c = (count (act U V c) : ℝ) := by
    cases c <;> rfl
  induction n generalizing b with
  | zero => exact e b
  | succ n ih =>
    rw [cost,compose,ih,e,count_comp,Nat.cast_mul,mul_comm]

theorem loads_eq_count (U V : Op) (p q : ℝ) (n : ℕ) :
    loads (count U) (count V) p q n =
      {v | ∃ a : Word n, 0 < fullWeight p q n a ∧ (count (compose U V n a.1 a.2) : ℝ) = v} := by
  simp only [loads,cost_eq_count]

/-- Illustrative square and triangular branch counts at reuse m=2. -/
theorem example_counts {J : Op} (hJ : J^2 = -1) :
    count (plus J 2) = 5 ∧ count (minus J 2) = 5 ∧
    count (plus hex 2) = 7 ∧ count (minus hex 2) = 3 := by
  have h := forced_count hJ 2
  refine ⟨h.1,h.2,Int.ofNat_inj.mp ?_,Int.ofNat_inj.mp ?_⟩
  · rw [count_exact,det_plus]
    decide
  · rw [count_exact,det_minus]
    decide

end Eighth.Reserve
