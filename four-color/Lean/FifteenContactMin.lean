import FifteenContactNet

/-!
只要给出一组真实输入实现所有类别，就能在这同一组输入内
击破任何更小的精确编码。这里不用搜索图形，也不用遍历拼接矩阵。
-/

namespace Xinghan.Marked.Contact


def eleven : List Kind :=
  [Kind.silent,Kind.zero,Kind.one (some .z),Kind.one (some .a),Kind.one (some .b),Kind.one none,
   Kind.two (some .z),Kind.two (some .a),Kind.two (some .b),Kind.two none,Kind.three]

def four : List Kind := [Kind.silent,Kind.zero,Kind.one none,Kind.three]

theorem all_listed (c : Kind) : c ∈ eleven := by
  rcases c with _|_|(_|(_|_|_))|(_|(_|_|_))|_ <;> decide

theorem four_listed (c : Kind) : width c ∈ four.map width := by
  rcases c with _|_|(_|(_|_|_))|(_|(_|_|_))|_ <;> decide

def Rich (sample : Kind → Signal) :=
  ∀ c, Law (sample c) ∧ kind (sample c) = c

variable {sample : Kind → Signal} {R S : Signal}

theorem vertex_tests (r : Rich sample) (h : Law R) (s : Law S) :
    kind R = kind S ↔ ∀ c, Vertex R (sample c) ↔ Vertex S (sample c) := by
  constructor
  · intro e c
    exact (vertex_exact h s).mp e _ (r c).1
  intro f
  apply (vertex_exact h s).mpr
  intro T g
  have v := f (kind T)
  have y := (r (kind T)).1
  rw [vertex_sum h y,vertex_sum s y,(r (kind T)).2] at v
  rw [vertex_sum h g,vertex_sum s g]
  exact v

theorem edge_tests (r : Rich sample) (h : Law R) (s : Law S) :
    width (kind R) = width (kind S) ↔ ∀ c, Edge R (sample c) ↔ Edge S (sample c) := by
  constructor
  · intro e c
    exact (edge_exact h s).mp e _ (r c).1
  intro f
  apply (edge_exact h s).mpr
  intro T g
  have v := f (kind T)
  have y := (r (kind T)).1
  rw [edge_sum h y,edge_sum s y,(r (kind T)).2] at v
  rw [edge_sum h g,edge_sum s g]
  exact v

def Faithful {A : Type} (sample : Kind → Signal) (join : Signal → Signal → Prop)
    (f : Kind → A) :=
  ∀ c d, f c = f d → ∀ e, join (sample c) (sample e) ↔ join (sample d) (sample e)

theorem vertex_minimal {A : Type} (r : Rich sample) {f : Kind → A}
    (h : Faithful sample Vertex f) : Function.Injective f := by
  intro c d eq
  have p := (vertex_tests r (r c).1 (r d).1).mpr (h c d eq)
  rw [(r c).2,(r d).2] at p
  exact p

theorem edge_minimal {A : Type} (r : Rich sample) {f : Kind → A}
    (h : Faithful sample Edge f) {c d : Kind} (eq : f c = f d) : width c = width d := by
  have p := (edge_tests r (r c).1 (r d).1).mpr (h c d eq)
  rw [(r c).2,(r d).2] at p
  exact p

theorem count_needed {A B : Type} {f : Kind → A} {g : Kind → B} (l : List Kind)
    (distinct : (l.map g).Nodup) (refine : ∀ i j, f i = f j → g i = g j)
    (codes : List A) (contain : ∀ i, f i ∈ codes) : l.length ≤ codes.length := by
  have n : (l.map f).Nodup := by
    induction l with
    | nil => exact List.nodup_nil
    | cons c t ih =>
      rw [List.map_cons,List.nodup_cons] at distinct ⊢
      refine ⟨?_,ih distinct.2⟩
      intro m
      obtain ⟨d,u,v⟩ := List.mem_map.mp m
      exact distinct.1 (List.mem_map.mpr ⟨d,u,refine d c v⟩)
  have sub : l.map f ⊆ codes := by
    intro i x
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp x
    exact contain j
  simpa using n.length_le_of_subset sub

theorem need_eleven {A : Type} (r : Rich sample) {f : Kind → A}
    (h : Faithful sample Vertex f) (codes : List A) (contain : ∀ i, f i ∈ codes) :
    11 ≤ codes.length :=
  count_needed (f:=f) (g:=id) eleven (by decide) (fun _ _ eq => vertex_minimal r h eq) codes contain

theorem need_four {A : Type} (r : Rich sample) {f : Kind → A}
    (h : Faithful sample Edge f) (codes : List A) (contain : ∀ i, f i ∈ codes) :
    4 ≤ codes.length :=
  count_needed (f:=f) (g:=width) four (by decide) (fun _ _ => edge_minimal r h) codes contain

end Xinghan.Marked.Contact
