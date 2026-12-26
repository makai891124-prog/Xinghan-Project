import Reduction

/-!
路径端点旋转。若首点 x 与后面的 u 相邻，可把 x 到 u 之前的
那一段倒过来，再由 x 直接走到 u。所有顶点及其出现次数保持不变。
-/
namespace Xinghan.Reduction

variable {V : Type}

def Trace (G : Graph V) (l : List V) : Prop :=
  ∀ (a b : V) (p q : List V), l = p ++ a :: b :: q → G.edge a b

theorem trace_step {G : Graph V} {x y : V} {t : List V}
    (h : Trace G (x :: y :: t)) : G.edge x y :=
  h x y [] t rfl

theorem trace_prepend {G : Graph V} {x y : V} {t : List V}
    (e : G.edge x y) (h : Trace G (y :: t)) : Trace G (x :: y :: t) := by
  intro a b p q eq
  cases p with
  | nil =>
    obtain ⟨rfl,tail⟩ := List.cons.inj eq
    obtain ⟨rfl,_⟩ := List.cons.inj tail
    exact e
  | cons _ s => exact h a b s q (List.cons.inj eq).2

theorem trace_drop_head {G : Graph V} {x : V} {t : List V}
    (h : Trace G (x :: t)) : Trace G t := by
  intro a b p q eq
  exact h a b (x :: p) q (congrArg (List.cons x) eq)

/-- 将左侧前缀逐步反向接到共享起点的一条新路径上。 -/
theorem trace_reverse_attach {G : Graph V} {x : V} {p q t : List V}
    (front : Trace G (x :: (p ++ t))) (rest : Trace G (x :: q)) :
    Trace G (p.reverse ++ x :: q) := by
  induction p generalizing x q with
  | nil => exact rest
  | cons y p ih =>
    have e : G.edge y x := G.symm (trace_step front)
    have step := ih (x := y) (q := x :: q) (trace_drop_head front) (trace_prepend e rest)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using step

theorem trace_rotate {G : Graph V} {x u : V} {p q : List V}
    (h : Trace G (x :: (p ++ u :: q))) (e : G.edge x u) :
    Trace G (p.reverse ++ x :: u :: q) := by
  have tail : Trace G (u :: q) := by
    intro a b l r eq
    apply h a b (x :: (p ++ l)) r
    rw [eq, List.cons_append, List.append_assoc]
  exact trace_reverse_attach h (trace_prepend e tail)

theorem rotate_perm {x u : V} {p q : List V} :
    (p.reverse ++ x :: u :: q).Perm (x :: (p ++ u :: q)) :=
  ((List.reverse_perm p).append_right (x :: u :: q)).trans List.perm_middle

theorem nd_rotate {x u : V} {p q : List V}
    (h : (x :: (p ++ u :: q)).Nodup) : (p.reverse ++ x :: u :: q).Nodup :=
  rotate_perm.nodup_iff.mpr h

theorem mem_rotate {x u z : V} {p q : List V} :
    z ∈ p.reverse ++ x :: u :: q ↔ z ∈ x :: (p ++ u :: q) :=
  rotate_perm.mem_iff

end Xinghan.Reduction
