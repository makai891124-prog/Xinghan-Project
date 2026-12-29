import FifteenPortsSplit

/-!
拨动一条共享边，只可能数到零、一次、两次。在这个范围内模三相等就是整数相等。两堆中每条出现的边都必须各用一次，连通性迫使其余顶点为空。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

theorem by_vertex (h : A.Perm B) : (edges A).Perm (edges B) := by
  have t (v : Star E) (s : List (Star E)) : edges (v::s) = edges [v] ++ edges s := rfl
  induction h with
  | nil => exact .refl _
  | cons v _ ih => rw [t,t]; exact ih.append_left _
  | swap x y l =>
    simp only [t y l,t x l,t x (y::l),t y (x::l)]
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ p q => exact p.trans q

def Banks (f : List (Star E)) :=
  ∃ A B : List (Star E), f.Perm (A++B) ∧ (edges A).Nodup ∧ (edges B).Nodup ∧
    (edges A).Perm (edges B)

variable [DecidableEq E]

theorem small_nd (t : ∀ e,s.count e≤1) : s.Nodup := by
  induction s with
  | nil => simp
  | cons a s ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro m
      have k := List.count_pos_iff.mpr m
      have j := t a
      rw [List.count_cons_self] at j
      omega
    · intro e
      have k := t e
      rw [List.count_cons] at k
      omega

theorem column_sum (s : List E) (e : E) (h : s.count e≤2) :
    dots (charge s (column e))=s.count e := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [charge]
    by_cases q : a=e
    · subst a
      rw [List.count_cons_self] at h ⊢
      have v := ih (by omega)
      rw [column,put_at]
      unfold column at v
      generalize charge s (put e .a bare)=i at v ⊢
      cases i <;> simp [dots,show -P.a=P.b from rfl] at v ⊢ <;> omega
    · simp only [List.count_cons,beq_iff_eq,q,ite_false,Nat.add_zero] at h ⊢
      rw [column,put_off q,show bare a=P.z from rfl,pz]
      exact ih h

theorem banks (p : Paired f) (c : Joined f) (r : Rival f) : Banks f := by
  obtain ⟨U,V,Z,j,u,h⟩ := r
  have k : Cut f (U++V) Z := by
    refine ⟨fun w => j.mem_iff.trans List.mem_append,?_⟩
    intro e
    rw [(by_vertex j).count_eq,edges_append,List.count_append]
  have l (e : E) :
      (edges U).count e=(edges V).count e ∧ (edges U).count e≤1 ∧
      (edges V).count e≤1 ∧ (e∈edges (U++V) → e∉edges Z) := by
    have t := k.2 e
    have o := only_two p e
    rw [edges_append,List.count_append] at t
    have eq := congrArg dots (h (column e))
    rw [lump,lump,column_sum _ _ (by omega),column_sum _ _ (by omega)] at eq
    refine ⟨eq,by omega,by omega,?_⟩
    intro a b
    have x := List.count_pos_iff.mpr a
    have y := List.count_pos_iff.mpr b
    rw [edges_append,List.count_append] at x
    omega
  have z : Z=[] := by
    apply Classical.byContradiction
    intro b
    obtain ⟨e,m,w⟩ := touch k c (by simp [u]) b
    exact (l e).2.2.2 m w
  rw [z,List.append_nil] at j
  exact ⟨U,V,j,small_nd (fun e => (l e).2.1),small_nd (fun e => (l e).2.2.1),
    List.perm_iff_count.mpr (fun e => (l e).1)⟩

end Xinghan.Marked.Ports
