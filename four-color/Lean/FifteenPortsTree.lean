import FifteenPortsCut

/-!
逐个顶点加进来。每次用一条跨界边单独拨动这个新顶点的三边之和，余下顶点看不见这条边。最后从树梢往回读，得到 n−1 个独立条件。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}

variable [DecidableEq E]

theorem single_total (m : e∈edges [v]) (q : (edges [v]).count e≤1) :
    total v (put e .a bare)≠.z := by
  unfold total
  by_cases a : v.1=e <;> by_cases b : v.2.1=e <;> by_cases c : v.2.2=e <;>
    simp [edges,put,a,b,c,Ne.symm,bare] at m q ⊢ <;> decide

theorem grow {A B : List (Star E)} (p : Paired f) (c : Joined f) (k : Cut f A B) (a : A≠[]) :
    ∃ T : List (Star E), T ⊆ B ∧ T.length=B.length ∧ Basis (names f) (T.map total) := by
  by_cases b : B=[]
  · subst B
    exact ⟨[],List.Subset.refl _,rfl,empty_basis _⟩
  obtain ⟨e,t,r⟩ := touch k c a b
  obtain ⟨v,m,u⟩ := find_star r
  obtain ⟨U,V,rfl⟩ := List.append_of_mem m
  have k' := shift_cut k
  have cv := k'.2 e
  rw [show edges (v::A)=edges [v]++edges A from rfl,List.count_append] at cv
  have ce := only_two p e
  have ne := List.count_pos_iff.mpr t
  have nv := List.count_pos_iff.mpr u
  have stop : e∉edges (U++V) := fun x => by
    have := List.count_pos_iff.mpr x
    omega
  obtain ⟨T,sub,len,basis⟩ := grow p c k' (by simp)
  have mem : v∈f := (k.1 _).mpr (.inr m)
  refine ⟨v::T,?_,?_,?_⟩
  · intro w z
    rcases List.mem_cons.mp z with rfl|w'
    · exact m
    · have := sub w'
      simp only [List.mem_append,List.mem_cons] at *
      grind
  · simp [len,Nat.add_assoc]
  · rw [List.map_cons]
    apply insert_form (y:=put e .a bare) basis (linear_total v) (support_three mem).1 _
      (single_total u (by omega))
    intro h j
    obtain ⟨w,o,rfl⟩ := List.mem_map.mp j
    have blank (i : E) (r : i∈edges (U++V)) : put e .a bare i=.z := by
      have q : i≠e := by intro q; exact stop (q ▸ r)
      rw [put_off q]
      rfl
    obtain ⟨d1,d2,d3⟩ := all_edges _ w (sub o)
    rw [total,blank _ d1,blank _ d2,blank _ d3]; rfl
termination_by B.length
decreasing_by
  subst_vars
  simp

theorem tree_rows (p : Paired f) (c : Joined f) (t : f≠[]) :
    ∃ T : List (Star E), T ⊆ f ∧ T.length+1=f.length ∧ Basis (names f) (T.map total) := by
  obtain ⟨v,B,rfl⟩ := List.exists_cons_of_ne_nil t
  have k : Cut (v::B) [v] B := by
    constructor
    · simp
    · intro e
      rw [show edges (v::B)=edges [v]++edges B from rfl,List.count_append]
  obtain ⟨T,s,u,r⟩ := grow p c k (by simp)
  exact ⟨T,fun _ m => List.mem_cons_of_mem _ (s m),by simp [u],r⟩

end Xinghan.Marked.Ports
