import FifteenBranchPreserve
import FifteenMirrorSearch
import FifteenMirrorMean

/-!
沿着输入的星表前进。遇见三端口时先核对三个值的和。每个边名在最后出现后立即读出。
不需要先验匹配、平面嵌入或一份合法赋值。允许平行边，也允许重复端口。
-/
namespace Xinghan.Marked.Branch

open Q

inductive Op (E : Type)
  | gate (v : Star E)
  | close (x : E)

variable {E : Type} {p q : List (Op E)} {x : E} {v : Star E}

def closed : List (Op E) → List E
  | [] => []
  | .gate _ :: p => closed p
  | .close x :: p => x :: closed p

def gates : List (Op E) → List (Star E)
  | [] => []
  | .gate v :: p => v :: gates p
  | .close _ :: p => gates p

def Valid : List (Op E) → Prop
  | [] => True
  | .gate v :: p => onStar (closed p) v ∧ Valid p
  | .close x :: p => x ∉ closed p ∧ Valid p

theorem closed_append (p q : List (Op E)) : closed (p++q) = closed p ++ closed q := by
  induction p with
  | nil => rfl
  | cons a _ ih => cases a <;> simp only [List.cons_append,closed,ih]

theorem Valid.covers (h : Valid p) : Covers (closed p) (gates p) := by
  induction p with
  | nil => simp [Covers,gates]
  | cons a p ih =>
    cases a with
    | gate v =>
      rw [Valid] at h
      intro w m
      rcases List.mem_cons.mp m with rfl|i
      · exact h.1
      exact ih h.2 w i
    | close x =>
      rw [Valid] at h
      intro w m
      obtain ⟨a,b,c⟩ := ih h.2 w m
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b,List.mem_cons_of_mem _ c⟩

variable [DecidableEq E]

def shut (x : E) (p : List (Op E)) :=
  if x ∈ closed p then p else .close x :: p

theorem Valid.shut (h : Valid p) (x : E) : Valid (Branch.shut x p) := by
  unfold Branch.shut
  split
  · exact h
  next a => exact ⟨a,h⟩

theorem gate_shut (x : E) (p : List (Op E)) : gates (shut x p) = gates p := by
  unfold shut
  split <;> rfl

theorem shut_name {s : List E} (h : closed p = dedup s) (x : E) :
    closed (shut x p) = dedup (x :: s) := by
  simp only [shut,h,mem_dedup,dedup]
  split <;> simp only [closed,h]

def order : List (Star E) → List (Op E)
  | [] => []
  | (a,b,c)::fs => .gate (a,b,c) :: shut a (shut b (shut c (order fs)))

theorem schedule (fs : List (Star E)) :
    Valid (order fs) ∧ gates (order fs) = fs ∧ closed (order fs) = names fs := by
  induction fs with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons v fs ih =>
    obtain ⟨x,y,z⟩ := v
    obtain ⟨h,g,m⟩ := ih
    unfold names at m
    have t := shut_name (shut_name (shut_name m z) y) x
    refine ⟨⟨?_,((h.shut _).shut _).shut _⟩,?_,t⟩
    · simp only [onStar,t,mem_dedup]
      simp
    simp only [order,gates,gate_shut,g]

end Xinghan.Marked.Branch
