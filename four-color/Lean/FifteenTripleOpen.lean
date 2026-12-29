import FifteenTripleTie

/-!
从一般费用算法的处理顺序中，暂不关闭三条外线。其余每条边仍按最后出现的位置求和，内边顺序允许置换。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {p q : List (Branch.Op E)} {x : E}

open Mode Branch

/-- Never close an edge that will be used by a later vertex. -/
def Forward : List (Op E) → Prop
  | [] => True
  | .gate _ :: p => Forward p
  | .close x :: p => x ∉ names (Branch.gates p) ∧ Forward p

def delayed (keep : List E) : List (Op E) → List (Op E)
  | [] => []
  | .gate u :: p => .gate u :: delayed keep p
  | .close e :: p =>
      if e ∈ keep then delayed keep p else .close e :: delayed keep p

theorem visits (s : List E) (p : List (Op E)) :
    Branch.gates (delayed s p) = Branch.gates p := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    cases o with
    | gate u => simp only [delayed,Branch.gates,ih]
    | close e => rw [delayed]; split <;> exact ih

theorem listed (s : List E) (p : List (Op E)) :
    closed (delayed s p) = (closed p).filter (fun e => decide (e ∉ s)) := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    cases o with
    | gate u => exact ih
    | close e =>
      by_cases m : e ∈ s <;> simp [delayed,m,closed,ih]

theorem unused (h : Valid p) (m : x ∉ closed p) : x ∉ names (Branch.gates p) := by
  have aux : ∀ f : List (Star E), Covers (closed p) f → x ∉ edges f := by
    intro f
    induction f with
    | nil => simp [edges]
    | cons u l ih =>
      intro hn
      obtain ⟨x',y,w⟩ := u
      obtain ⟨a,b,c⟩ := hn _ List.mem_cons_self
      have z := ih (fun v hv => hn v (List.mem_cons_of_mem _ hv))
      simp only [edges,List.mem_cons]
      rintro (rfl|rfl|rfl|t)
      · exact m a
      · exact m b
      · exact m c
      exact z t
  rw [names,mem_dedup]
  exact aux _ h.covers

theorem delayed_forward (s : List E) (h : Valid p) : Forward (delayed s p) := by
  induction p with
  | nil => trivial
  | cons o p ih =>
    cases o with
    | gate u => exact ih h.2
    | close e =>
      rw [delayed]
      split
      · exact ih h.2
      rw [Forward,visits]
      exact ⟨unused h.2 h.1,ih h.2⟩

def watch (f : List (Star E)) (v : Star E) := delayed (legs v) (order f)

theorem setup (h : Patch s f v) :
    Forward (watch f v) ∧ Branch.gates (watch f v) = f ∧ (closed (watch f v)).Perm s := by
  obtain ⟨u,k,m⟩ := schedule f
  refine ⟨delayed_forward _ u,(visits _ _).trans k,?_⟩
  rw [watch,listed,m]
  apply (List.perm_ext_iff_of_nodup ((names_nodup f).filter _) h.nodup).mpr
  intro e
  simp only [List.mem_filter,decide_eq_true_eq,h.names_iff]
  constructor
  · exact fun a => a.1.resolve_right a.2
  exact fun a => ⟨.inl a,fun w => h.outside w a⟩

end Xinghan.Marked.Triple
