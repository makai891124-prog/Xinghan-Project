import FifteenCeiling

/-!
实边读数都是自由边的二进制一次式加常数。
数量恰为 k 时，其 k 次齐次部分仍在基域上，低次部分的系数任意。
所以能达到的最小点数有时会比首个非零域系数多一。
-/

namespace Xinghan.Marked
open Q
variable {n : Nat}

def joinPow : {n : Nat} → Powers n → Powers n → Powers n
  | _, .nil, .nil => .nil
  | _, .cons i p, .cons j q => .cons (i+j) (joinPow p q)

theorem wt_join (p q : Powers n) : wt (joinPow p q) = wt p + wt q := by
  induction p with
  | nil => cases q; rfl
  | cons i p ih => cases q with
    | cons j q => simp only [joinPow,wt,ih]; omega

theorem nmul_join (p q : Powers n) (x : Points n) : nmul (joinPow p q) x = nmul p x * nmul q x := by
  induction p with
  | nil => cases q; cases x; rfl
  | cons i p ih => cases q with
    | cons j q => cases x with
      | cons a t => rw [joinPow,nmul,nmul,nmul,power_join,ih,swapMul]

inductive Pay (n k : Nat) : (Points n → Q) → Prop where
  | full (p : Powers n) (h : wt p = k) : Pay n k (nmul p)
  | low (p : Powers n) (c : Q) (h : wt p < k) : Pay n k (fun x => c * nmul p x)
  | add {f g : Points n → Q} (a : Pay n k f) (b : Pay n k g) : Pay n k (fun x => f x + g x)

theorem pay_product {f g : Points n → Q} {u v : Nat} (a : Pay n u f) (b : Pay n v g) :
    Pay n (u+v) (fun x => f x * g x) := by
  induction a with
  | full p h =>
    induction b with
    | full q k =>
      simpa only [← nmul_join] using Pay.full (n := n) (k := u+v) (joinPow p q) (by rw [wt_join,h,k])
    | low q c k =>
      have w := Pay.low (n := n) (k := u+v) (joinPow p q) c (by rw [wt_join,h]; omega)
      simpa only [nmul_join,← massoc,prodQ c (nmul p _)] using w
    | add _ _ i j => simp only [splash]; exact .add i j
  | low p c h =>
    induction b with
    | full q k =>
      simpa only [nmul_join,massoc] using Pay.low (n := n) (k := u+v) (joinPow p q) c
        (by rw [wt_join,k]; omega)
    | low q d k =>
      have w := Pay.low (n := n) (k := u+v) (joinPow p q) (c*d) (by rw [wt_join]; omega)
      simp only [nmul_join] at w
      simp only [swapMul c (nmul p _) d]
      exact w
    | add _ _ i j => simp only [splash]; exact .add i j
  | add _ _ i j => simp only [spread]; exact .add i j

def blanks : (n : Nat) → Powers n
  | 0 => .nil
  | n+1 => .cons 0 (blanks n)

theorem blanks_wt (n : Nat) : wt (blanks n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [blanks,wt,ih]

theorem blanks_at (x : Points n) : nmul (blanks n) x = 1 := by
  induction x with
  | nil => rfl
  | cons i t ih => simp only [blanks,nmul,raisedQ,one_mul,ih]

def readDots : List (Points n → Q) → Points n → Q
  | [], _ => 1
  | f::t, x => f x * readDots t x

theorem pay_inputs (l : List (Points n → Q)) (h : ∀ f ∈ l, Pay n 1 f) :
    Pay n l.length (readDots l) := by
  induction l with
  | nil =>
    have e : readDots (n := n) [] = nmul (blanks n) := funext fun x => (blanks_at x).symm
    rw [e]; exact .full _ (blanks_wt n)
  | cons f t ih =>
    have a := pay_product (h f List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)))
    rw [Nat.add_comm 1] at a
    exact a

theorem pay_fewer {l : Cloud n} {k j : Nat} (h : bounded l k) {f : Points n → Q}
    (a : Pay n j f) (s : j < k) : sense l f = 0 := by
  induction a with
  | full p u => exact sense_lower h p (by omega)
  | low p c u => rw [sense_scale,sense_lower h p (by omega),mul0]
  | add _ _ i j => rw [sense_add,i,j,zero_add]

theorem pay_critical {l : Cloud n} {k : Nat} (h : bounded l k) (t : baseTop l k)
    {f : Points n → Q} (a : Pay n k f) : echo (sense l f) = 0 := by
  induction a with
  | full p u => exact (echo_null _).mpr (sense_top_bit h t _ u)
  | low p c u => rw [sense_scale,sense_lower h p u,mul0]; rfl
  | add _ _ i j => rw [sense_add,echo_add,i,j,zero_add]

theorem pay_fixed (n : Nat) (c : Q) : Pay n 1 (fun _ => c) := by
  have h := Pay.low (n := n) (k := 1) (blanks n) c (by rw [blanks_wt]; decide)
  simpa only [blanks_at,mul1] using h

theorem pay_list_lower {l : Cloud n} {k : Nat} (h : bounded l k)
    (lst : List (Points n → Q)) (b : ∀ f ∈ lst, Pay n 1 f)
    (e : echo (sense l (readDots lst)) = 1) :
    k ≤ lst.length ∧ (baseTop l k → k < lst.length) := by
  have q := pay_inputs lst b
  have a : k ≤ lst.length := by
    apply Nat.le_of_not_gt
    intro w
    rw [pay_fewer h q w] at e
    exact one_nz e.symm
  refine ⟨a,fun r => ?_⟩
  by_cases j : lst.length = k
  · rw [j] at q
    exact False.elim (one_nz (e.symm.trans (pay_critical h r q)))
  omega

theorem pay_empty (f : Points n → Q) : echo (sense [] f) = 0 := by
  rw [sense_nil]; rfl

theorem split_powers (p : Powers n) :
    wt p = 0 ∧ (∀ x, nmul p x = 1) ∨
    ∃ u v : Powers n, wt u = 1 ∧ wt p = wt v + 1 ∧
      ∀ x, nmul p x = nmul u x * nmul v x := by
  induction p with
  | nil => exact .inl ⟨rfl, by intro x; cases x; rfl⟩
  | @cons n i t ih =>
    cases i with
    | zero =>
      rcases ih with ⟨h,a⟩ | ⟨u,v,w,g,k⟩
      · left
        refine ⟨by rw [wt,h],?_⟩
        intro x
        cases x with
        | cons b r => rw [nmul,raisedQ,a,one_mul]
      right
      refine ⟨.cons 0 u,.cons 0 v,by simp [wt,w],by simp [wt,g],?_⟩
      intro x
      cases x with
      | cons b r => simp only [nmul,raisedQ,one_mul,k]
    | succ i =>
      right
      refine ⟨.cons 1 (blanks n),.cons i t,by simp [wt,blanks_wt],by simp only [wt]; omega,?_⟩
      intro x
      cases x with
      | cons b r => simp only [nmul,raisedQ,blanks_at,mul1,massoc]

end Xinghan.Marked
