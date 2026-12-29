import FifteenPortsSize

/-!
从一个非空顶点集走向剩下的顶点。若两部分没有共享边，就能构造一个局部处处常值却全图不常值的标记。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}

theorem triples (f : List (Star E)) : (edges f).length = 3*f.length := by
  induction f with
  | nil => rfl
  | cons v f ih =>
    simp only [edges,List.length_cons,ih]; omega

variable [DecidableEq E]

theorem twice (m : Paired f) : 2*(names f).length=3*f.length := by
  have h := (names_pair m).length_eq
  rw [triples,List.length_append] at h
  omega

theorem count_small (h : s.Nodup) (e : E) : s.count e≤1 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨t,r⟩ := List.nodup_cons.mp h
    by_cases q : e=a
    · rw [q,List.count_cons_self,List.count_eq_zero_of_not_mem t]; decide
    · simpa [List.count_cons, Ne.symm q] using ih r

theorem only_two (m : Paired f) (e : E) : (edges f).count e≤2 := by
  obtain ⟨s,h,t⟩ := m
  rw [t.count_eq,List.count_append]
  have q := count_small h e
  omega

def Cut (f A B : List (Star E)) :=
  (∀ v, v∈f ↔ v∈A ∨ v∈B) ∧
  ∀ e,(edges f).count e=(edges A).count e + (edges B).count e

theorem shift_cut {U V : List (Star E)} (k : Cut f A (U++v::V)) :
    Cut f (v::A) (U++V) := by
  constructor
  · intro w
    simp only [k.1,List.mem_cons,List.mem_append]
    grind
  · intro e
    rw [k.2,edges_append,edges_append,
      show edges (v::V)=edges [v]++edges V from rfl,
      show edges (v::A)=edges [v]++edges A from rfl]
    simp only [List.count_append]
    omega

def partitionBy (A : List (Star E)) (e : E) : P :=
  if e ∈ edges A then .a else .z

theorem touch (k : Cut f A B) (c : Joined f) (a : A≠[]) (b : B≠[]) :
    ∃ e∈edges A,e∈edges B := by
  apply Classical.byContradiction
  intro h
  have off (e : E) (p : e∈edges B) : partitionBy A e=.z := by
    have m : e∉edges A := fun t => h ⟨e,t,p⟩
    simp [partitionBy,m]
  have on (e : E) (p : e∈edges A) : partitionBy A e=.a := by simp [partitionBy,p]
  have flat : ∀ v∈f,flatAt v (partitionBy A) := by
    intro v m
    rcases (k.1 v).mp m with u|u
    · obtain ⟨j,l,r⟩ := all_edges A _ u
      simp only [flatAt,on _ j,on _ l,on _ r,and_self]
    · obtain ⟨j,l,r⟩ := all_edges B _ u
      simp only [flatAt,off _ j,off _ l,off _ r,and_self]
  obtain ⟨u,t,rfl⟩ := List.exists_cons_of_ne_nil a
  obtain ⟨v,s,rfl⟩ := List.exists_cons_of_ne_nil b
  have j := (all_edges f u ((k.1 _).mpr (.inl List.mem_cons_self))).1
  have l := (all_edges f v ((k.1 _).mpr (.inr List.mem_cons_self))).1
  have r := c _ flat _ j _ l
  rw [on _ (all_edges _ u List.mem_cons_self).1,off _ (all_edges _ v List.mem_cons_self).1] at r
  contradiction

omit [DecidableEq E] in
theorem find_star (m : e∈edges f) : ∃ v∈f,e∈edges [v] := by
  induction f with
  | nil => simp [edges] at m
  | cons v f ih =>
    change e∈edges [v]++edges f at m
    rcases List.mem_append.mp m with a|b
    · exact ⟨v,List.mem_cons_self,a⟩
    · obtain ⟨w,h,r⟩ := ih b
      exact ⟨w,List.mem_cons_of_mem _ h,r⟩

end Xinghan.Marked.Ports
