import Std

/-!
# 任意有限事件列的容斥计数

底表和事件表都按位置计数，即使同一事件在不同时刻重复出现也适用。
选择子列时保留原顺序。所有证明都对任意列表成立，不需要计算某张图的事件表。
-/

namespace Xinghan.Sieve

variable {X I : Type}

noncomputable def restrictTo (u : List X) (P : X → Prop) : List X := by
  classical
  exact u.filter (fun x => decide (P x))

noncomputable def count (u : List X) (P : X → Prop) : Nat :=
  (restrictTo u P).length

def hit (L : List I) (M : I → X → Prop) (x : X) : Prop :=
  ∃ i ∈ L, M i x

def meet (L : List I) (M : I → X → Prop) (x : X) : Prop :=
  ∀ i ∈ L, M i x

theorem hit_cons (i : I) (L : List I) (M : I → X → Prop) (x : X) :
    hit (i :: L) M x ↔ M i x ∨ hit L M x := by
  simp [hit]

theorem meet_cons (i : I) (L : List I) (M : I → X → Prop) (x : X) :
    meet (i :: L) M x ↔ M i x ∧ meet L M x := by
  simp [meet]

theorem count_congr {u : List X} {P Q : X → Prop} (h : ∀ x ∈ u, P x ↔ Q x) :
    count u P = count u Q := by
  classical
  unfold count restrictTo
  apply congrArg List.length
  exact List.filter_congr (fun x hx => by simp [h x hx])

theorem count_none {u : List X} {P : X → Prop} (h : ∀ x ∈ u, ¬ P x) :
    count u P = 0 := by
  classical
  have empty : restrictTo u P = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨m,y⟩ := List.mem_filter.mp hx
    exact h x m (of_decide_eq_true y)
  rw [count,empty]
  rfl

theorem count_all {u : List X} {P : X → Prop} (h : ∀ x ∈ u, P x) :
    count u P = u.length := by
  classical
  exact List.length_filter_eq_length_iff.mpr (fun x hx => decide_eq_true (h x hx))

theorem count_le (u : List X) (P : X → Prop) : count u P ≤ u.length := by
  classical
  exact List.length_filter_le _ _

theorem count_restrict (u : List X) (P Q : X → Prop) :
    count (restrictTo u P) Q = count u (fun x => P x ∧ Q x) := by
  classical
  simp [count, restrictTo, List.filter_filter, Bool.and_comm]

theorem count_union (u : List X) (P Q : X → Prop) :
    count u (fun x => P x ∨ Q x) + count (restrictTo u P) Q =
      count u P + count u Q := by
  rw [count_restrict]
  induction u with
  | nil => rfl
  | cons x u ih =>
    unfold count restrictTo at *
    simp at ih
    by_cases a : P x <;> by_cases b : Q x <;> simp [a,b] <;> omega

theorem hit_step (u : List X) (i : I) (L : List I) (M : I → X → Prop) :
    count u (hit (i :: L) M) + count (restrictTo u (M i)) (hit L M) =
      count u (M i) + count u (hit L M) := by
  rw [count_congr (fun x _ => hit_cons i L M x)]
  exact count_union u _ _

theorem hit_nil (u : List X) (M : I → X → Prop) : count u (hit [] M) = 0 :=
  count_none (by simp [hit])

/-! ## 前两阶 -/

noncomputable def first (u : List X) (L : List I) (M : I → X → Prop) : Nat :=
  (L.map (fun i => count u (M i))).sum

/-- 只计先后位置不同且前者在先的对，每对恰好一次。 -/
noncomputable def second (u : List X) (L : List I) (M : I → X → Prop) : Nat :=
  match L with
  | [] => 0
  | i :: rest => first (restrictTo u (M i)) rest M + second u rest M

theorem first_cons (u : List X) (i : I) (L : List I) (M : I → X → Prop) :
    first u (i :: L) M = count u (M i) + first u L M := by simp [first]

theorem second_cons (u : List X) (i : I) (L : List I) (M : I → X → Prop) :
    second u (i :: L) M =
      (L.map (fun j => count u (fun x => M i x ∧ M j x))).sum + second u L M := by
  simp [second,first,count_restrict]

theorem union_bound (u : List X) (L : List I) (M : I → X → Prop) :
    count u (hit L M) ≤ first u L M := by
  induction L with
  | nil => simp [hit_nil,first]
  | cons i L ih =>
    have := hit_step u i L M
    rw [first_cons]
    omega

theorem bonferroni_two (u : List X) (L : List I) (M : I → X → Prop) :
    first u L M ≤ count u (hit L M) + second u L M := by
  induction L with
  | nil => simp [first]
  | cons i L ih =>
    have := hit_step u i L M
    have sub := union_bound (restrictTo u (M i)) L M
    rw [first_cons,second]
    omega

/-! ## 全部非空位置子列 -/

def selections : List I → List (List I)
  | [] => []
  | i :: L => [i] :: (selections L ++ (selections L).map (List.cons i))

noncomputable def term (u : List X) (M : I → X → Prop) (S : List I) : Int :=
  (-1 : Int) ^ (S.length + 1) * (count u (meet S M) : Int)

noncomputable def full (u : List X) (L : List I) (M : I → X → Prop) : Int :=
  ((selections L).map (term u M)).sum

theorem term_single (u : List X) (M : I → X → Prop) (i : I) :
    term u M [i] = (count u (M i) : Int) := by
  have h : meet [i] M = M i := by funext x; simp [meet]
  unfold term
  rw [h, show (-1 : Int) ^ ([i].length + 1) = 1 by simp [Int.pow_succ'], Int.one_mul]

theorem term_step (u : List X) (M : I → X → Prop) (i : I) (S : List I) :
    term u M (i :: S) = -term (restrictTo u (M i)) M S := by
  unfold term
  rw [count_restrict, count_congr (fun x _ => meet_cons i S M x), List.length_cons,
    Int.pow_succ']
  simp [Int.neg_mul]

theorem sum_neg (ss : List (List I)) (f : List I → Int) :
    (ss.map (fun S => -f S)).sum = -(ss.map f).sum := by
  induction ss with
  | nil => rfl
  | cons S rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    omega

theorem full_step (u : List X) (i : I) (L : List I) (M : I → X → Prop) :
    full u (i :: L) M = count u (M i) + full u L M - full (restrictTo u (M i)) L M := by
  unfold full
  rw [selections,List.map_cons,List.sum_cons,term_single,List.map_append,List.sum_append,
    List.map_map]
  have eq : term u M ∘ List.cons i = fun S => -term (restrictTo u (M i)) M S :=
    funext (term_step u M i)
  rw [eq,sum_neg]
  omega

/-- 每个非空位置子列贡献一项，奇数阶加、偶数阶减。 -/
theorem inclusion_exclusion (u : List X) (L : List I) (M : I → X → Prop) :
    (count u (hit L M) : Int) = full u L M := by
  induction L generalizing u with
  | nil => rw [hit_nil]; rfl
  | cons i L ih =>
    have := hit_step u i L M
    rw [full_step, ← ih u, ← ih (restrictTo u (M i))]
    omega

end Xinghan.Sieve
