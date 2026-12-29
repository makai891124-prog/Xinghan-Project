import FifteenTripleRun

/-!
只取筛选后仍保留的内部原始点表。每个线性问题都能在这张表上取到全局最小的正向回答，或确定原表没有非零回答。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode Branch

variable {w : Row E → Q} {x y : Card E}

def project (w : Row E → Q) (x : Card E) : Entry (Card E) Unit :=
  ⟨x,x.cost,fun _ => w x.row⟩

def pick (xs : List (Card E)) (w : Row E → Q) :=
  (pivot () (xs.map (project w))).map Entry.tag

def Best (s : List E) (f : List (Star E)) (w : Row E → Q) (x : Card E) : Prop :=
  x.cost = mass s x.tag ∧ x.row = part s (test f) x.tag ∧ w x.row ≠ 0 ∧
  ∀ d, w (part s (test f) d) ≠ 0 → x.cost ≤ mass s d

theorem get_hit (h : Patch s f v) (l : Linear w)
    (u : w (part s (test f) d) ≠ 0) :
    ∃ x ∈ poolOpen f v, x.cost ≤ mass s d ∧ w x.row ≠ 0 := by
  rw [← current_eq h] at u
  obtain ⟨k,m,r,t⟩ := retained_open h d w l u
  rw [stored h,← mass_perm (setup h).2.2 d]
  exact ⟨candidate (watch f v) k,List.mem_map_of_mem m,r,t⟩

theorem absent (h : Patch s f v) (l : Linear w)
    (a : pick (poolOpen f v) w = none) (d : E → P) : w (part s (test f) d) = 0 := by
  have c := Option.map_eq_none_iff.mp a
  by_cases u : w (part s (test f) d) = 0
  · exact u
  obtain ⟨k,m,_,n⟩ := get_hit h l u
  exact (n (pivot_none c (project w k) (List.mem_map_of_mem m))).elim

theorem authentic (h : Patch s f v) (m : x ∈ poolOpen f v) :
    x.cost=mass s x.tag ∧ x.row=part s (test f) x.tag := by
  rw [stored h] at m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
  exact ⟨mass_perm (setup h).2.2 d,current_eq h d⟩

theorem picked (h : Patch s f v) (l : Linear w)
    (a : pick (poolOpen f v) w = some x) : Best s f w x := by
  unfold pick at a
  cases p : pivot () ((poolOpen f v).map (project w)) with
  | none => simp [p] at a
  | some y =>
    rw [p] at a
    obtain ⟨m,k,u⟩ := pivot_ready p
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    have eq : b=x := Option.some.inj a
    subst x
    obtain ⟨r,y⟩ := authentic h mb
    refine ⟨r,y,k,?_⟩
    intro d z
    obtain ⟨q,mq,g,t⟩ := get_hit h l z
    exact Nat.le_trans (u _ (List.mem_map_of_mem mq) t) g

end Xinghan.Marked.Triple
