import FifteenRibbonPins

/-!
扫描有限边表，遇到没有代表的可达类就挑一条。存在性的证明使用经典逻辑，实际有限表只需要连通分量。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

theorem add_distinct (a : Different fs M L)
    (h : ∀ y ∈ L, ¬Group fs M x y) : Different fs M (x::L) := by
  intro i hi j hj u
  rcases List.mem_cons.mp hi with rfl|ii <;> rcases List.mem_cons.mp hj with rfl|jj
  · rfl
  · exact False.elim (h _ jj u)
  · exact False.elim (h _ ii (back u))
  exact a _ ii _ jj u

theorem select_roots (fs : List (Star E)) (M s : List E) :
    ∃ l : List E, Clean fs M l ∧ Different fs M l ∧ l.Nodup ∧
    (∀ y ∈ s, Active fs M y → ∃ x∈l, Group fs M x y) := by
  induction s with
  | nil => exact ⟨[],by simp [Clean,Different]⟩
  | cons x s ih =>
    obtain ⟨l,u,a,b,e⟩ := ih
    by_cases y : Active fs M x ∧ ¬∃ i∈l, Group fs M i x
    · have h : ∀ z ∈ l, ¬Group fs M x z := fun z v r => y.2 ⟨z,v,back r⟩
      have t : x∉l := fun v => h _ v (here ..)
      refine ⟨x::l,?_,add_distinct a h,List.nodup_cons.mpr ⟨t,b⟩,?_⟩
      · intro z j
        rcases List.mem_cons.mp j with rfl|j
        · exact y.1
        exact u z j
      intro z f g
      rcases List.mem_cons.mp f with rfl|f
      · exact ⟨z,List.mem_cons_self,here ..⟩
      obtain ⟨i,j,t⟩ := e _ f g
      exact ⟨i,List.mem_cons_of_mem _ j,t⟩
    refine ⟨l,u,a,b,?_⟩
    intro z f g
    rcases List.mem_cons.mp f with rfl|f
    · exact Classical.byContradiction (fun i => y ⟨g,i⟩)
    exact e _ f g

theorem has_roots (fs : List (Star E)) (M : List E) :
    ∃ l, Roots fs M l := by
  obtain ⟨l,u,v,a,t⟩ := select_roots fs M (names fs)
  exact ⟨l,u,v,a,fun y h => t y h.1 h⟩

end Xinghan.Marked.Ribbon
