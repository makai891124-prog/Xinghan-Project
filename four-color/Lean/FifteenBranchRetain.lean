import FifteenBranchFront

/-!
任意一份前缀标记只要能回答某个问题，保留下来的真实标记中就有一个费用不更高的回答者。
同一批保留者应付所有后半图，具体选哪一份可以随后半图而变。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}
variable {tags : List (E → P)}

def Enough (p : List (Op E)) (tags : List (E → P)) : Prop :=
  ∀ d f, Linear f → f (current p d) ≠ 0 →
    ∃ b ∈ tags, mass (closed p) b ≤ mass (closed p) d ∧ f (current p b) ≠ 0

theorem retained (h : Enough p tags) : Enough p (select p tags) := by
  intro d f l v
  obtain ⟨b,m,k,w⟩ := h d f l v
  have bm : candidate p b ∈ tags.map (candidate p) := List.mem_map_of_mem m
  obtain ⟨e,em,q,u,t⟩ := preserve l (all_columns p tags) bm w
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp em
  exact ⟨a,q,Nat.le_trans u k,t⟩

theorem keep_tag {d : E → P} (m : d ∈ select p tags) : d ∈ tags := by
  obtain ⟨e,n,r⟩ := origin m
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp n
  exact (show b = d from r) ▸ mb

theorem initial : Enough ([] : List (Op E)) [bare] := by
  intro d f _ w
  exact ⟨_,List.mem_cons_self,Nat.le_refl _,w⟩

theorem to_right (h : Enough p tags) (q : List (Op E)) (d : E → P) (c : E → P)
    (v : run (p++q) d start c ≠ 0) :
    ∃ b ∈ tags, mass (closed p) b ≤ mass (closed p) d ∧
      run q d (current p b) c ≠ 0 := by
  rw [chain] at v
  exact h d _ (future q d c) v

omit [DecidableEq E] in
theorem cost_right (s t : List E) (d : E → P) : mass (s++t) d = mass s d + mass t d := by
  induction s with
  | nil => simp [mass]
  | cons x s ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

omit [DecidableEq E] in
theorem cost_same {s : List E} (a : ∀ x ∈ s, d x = b x) : mass s d = mass s b := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [mass,mass,a x List.mem_cons_self,ih (fun y m => a y (List.mem_cons_of_mem _ m))]

theorem now (p : List (Op E)) (a : Op E) (d : E → P) :
    current (p++[a]) d = applyOp a d (current p d) := chain _ _ _ _

end Xinghan.Marked.Branch
