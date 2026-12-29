import FifteenRibbonSplitAll

/-!
每个合法指数表的零位置恰为一组匹配。不同匹配的限制函数互不重叠，所有匹配的和恢复原始三端口函数。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

omit [DecidableEq E] in
theorem one_zero {i j k : P} (t : distinct i j k) : i=.z ∨ j=.z ∨ k=.z := by
  unfold distinct at t
  cases i <;> cases j <;> cases k <;> simp_all

omit [DecidableEq E] in
theorem centered_pair (t : distinct (b x) (b y) (b z))
    (a : x∈M ↔ b x=.z) (j : y∈M ↔ b y=.z) (k : z∈M ↔ b z=.z)
    (h : b z=.z) : center M x y z := by
  exact ⟨fun e => t.2.2 (h.trans (a.mp e).symm),fun e => t.2.1 ((j.mp e).trans h.symm),
    fun u => t.1 (congrArg b u),k.mpr h⟩

theorem exactly (a : M⊆names fs) (t : Tells (names fs) b M) (h : Proper fs b) :
    Matching fs M ∧ blank M b := by
  refine ⟨⟨fun _ e => a e,?_⟩,fun x e => (t x (a e)).mp e⟩
  rintro ⟨x,y,z⟩ e
  have v : distinct (b x) (b y) (b z) := (sum_zero_iff ..).mp (h _ e)
  obtain ⟨i,j,k⟩ := names_cover fs _ e
  have u := t x i
  have w := t y j
  have s := t z k
  rcases one_zero v with r|r|r
  · exact .inr (.inl (centered_pair (turn v) w s u r))
  · exact .inr (.inr (centered_pair (turn (turn v)) s u w r))
  exact .inl (centered_pair v u w s r)

theorem tells (m : Matching fs M) (g : Realizes fs M b) : Tells (names fs) b M := by
  intro x e
  exact ⟨g.2 x, fun v => Classical.byContradiction (fun a => away m g ⟨e,a⟩ v)⟩

noncomputable def part (fs : List (Star E)) (M : List E) : Row E := by
  classical
  exact if Matching fs M then Needle.keep fs M else fun _ => 0

theorem valid_part (m : Matching fs M) : part fs M=Needle.keep fs M := by
  classical
  rw [part,ite_eq_left m]

theorem invalid_part (m : ¬Matching fs M) : part fs M=fun _ => 0 := by
  classical
  rw [part,ite_eq_right m]

theorem member (t : part fs M b≠0) : Matching fs M ∧ Realizes fs M b := by
  by_cases m : Matching fs M
  · rw [valid_part m] at t
    exact ⟨m,(kept fs M _).mp t⟩
  rw [invalid_part m] at t
  exact False.elim (t rfl)

theorem unique_part (fs : List (Star E)) (b : E → P) :
    addOver (names fs) (fun M => part fs M b)=test fs b := by
  apply lookup b (names_nodup fs)
  · intro M a h
    by_cases v : Proper fs b
    · obtain ⟨m,u⟩ := exactly a h v
      rw [valid_part m,Needle.keep,inspect_at M bare _ _ u]
    change part fs M b=test fs b
    rw [test_bad _ _ v]
    exact Classical.byContradiction (fun e => v (member e).2.1)
  intro M _ h
  exact Classical.byContradiction (fun e => h (tells (member e).1 (member e).2))

end Xinghan.Marked.Ribbon
