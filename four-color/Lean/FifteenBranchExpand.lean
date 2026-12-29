import FifteenBranchRetain

/-!
每封一条新边，先尝试零、一、二点，然后按主元消除多余的标签。
新边没在旧边清单里出现，故可以把旧方案与新符号放在同一份标记中。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}
variable {tags : List (E → P)}

def children : Op E → (E → P) → List (E → P)
  | .gate _, d => [d]
  | .close x, d => [put x .z d, put x .a d, put x .b d]

theorem merge {a : Op E} (u : (closed (p++[a])).Nodup) (d b : E → P) :
    ∃ e ∈ children a b, (∀ x ∈ closed p, e x = b x) ∧
      (∀ x ∈ closed [a], e x = d x) := by
  cases a with
  | gate v => exact ⟨b,List.mem_cons_self,fun _ _ => rfl,by simp [closed]⟩
  | close x =>
    rw [closed_append] at u
    refine ⟨put x (d x) b,?_,?_,?_⟩
    · cases d x <;> simp [children]
    · intro y m
      exact put_off ((List.nodup_append.mp u).2.2 y m x List.mem_cons_self) _ _
    · simpa only [closed,List.mem_singleton] using
        (show ∀ y, y = x → put x (d x) b y = d y by intro y h; subst y; rw [put_at])

theorem expanded {a : Op E} (h : Enough p tags)
    (u : (closed (p++[a])).Nodup) : Enough (p++[a]) (tags.flatMap (children a)) := by
  intro d f l v
  rw [now] at v
  obtain ⟨b,m,k,w⟩ := h d _ (pull l a d) v
  obtain ⟨e,he,old,latest⟩ := merge u d b
  refine ⟨e,List.mem_flatMap.mpr ⟨b,m,he⟩,?_,?_⟩
  · rw [closed_append,cost_right,cost_right,cost_same old,cost_same latest]
    exact Nat.add_le_add_right k _
  have eq : current (p++[a]) e = applyOp a d (current p b) := by
    unfold current
    rw [chain,run_agree old,run_agree latest]
    rfl
  rw [eq]
  exact w

def next (p : List (Op E)) (a : Op E) (tags : List (E → P)) :=
  select (p++[a]) (tags.flatMap (children a))

theorem next_enough {a : Op E} (h : Enough p tags) (u : (closed (p++[a])).Nodup) :
    Enough (p++[a]) (next p a tags) := retained (expanded h u)

def walk (p : List (Op E)) (tags : List (E → P)) : List (Op E) → List (E → P)
  | [] => tags
  | a :: q => walk (p++[a]) (next p a tags) q

theorem through_all (h : Enough p tags) (u : (closed (p++q)).Nodup) :
    Enough (p++q) (walk p tags q) := by
  induction q generalizing p tags with
  | nil => rw [List.append_nil,walk]; exact h
  | cons a q ih =>
    have u' : (closed ((p++[a])++q)).Nodup := by simpa using u
    have n : (closed (p++[a])).Nodup := by
      rw [closed_append] at u'
      exact (List.nodup_append.mp u').1
    rw [walk]
    simpa only [List.append_assoc,List.singleton_append] using ih (next_enough h n) u'

end Xinghan.Marked.Branch
