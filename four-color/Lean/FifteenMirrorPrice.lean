import FifteenMirrorList

/-!
每对不同的方向至少要两次有关的试问。三组各两问，加上不可缺的三条对角单项，固定提问恰好九次。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

variable {L : List Mark}

theorem match_true (h : Fixed L) (x y : P) :
    ∃ q ∈ L, query (.one x y) q=true := by
  obtain ⟨q,t,w⟩ := separate_by h (show Mark.one x y≠.void by simp)
  rw [method_swap .void] at w
  exact ⟨q,t,by simpa [query] using w⟩

theorem two_needed (h : Fixed L) (u : x≠y) :
    ∃ q ∈ L, ∃ t ∈ L, q≠t ∧ tag q=some (-(x+y)) ∧ tag t=some (-(x+y)) := by
  obtain ⟨q,t,w⟩ := separate_by h (show Mark.one x y≠.one y x by simp [u])
  have k : ∀ d, query (.one y x) d=true → tag d=some (-(x+y)) :=
    fun _ p => by rw [addp]; exact tagged (Ne.symm u) p
  by_cases a : query (.one x y) q=true
  · obtain ⟨r,f,g⟩ := match_true h y x
    refine ⟨q,t,r,f,?_,tagged u a,k _ g⟩
    rintro rfl
    exact w (a.trans g.symm)
  have b : query (.one y x) q=true := by
    cases e : query (.one y x) q with
    | true => rfl
    | false => exact False.elim (w ((Bool.eq_false_iff.mpr a).trans e.symm))
  obtain ⟨r,f,g⟩ := match_true h x y
  refine ⟨q,t,r,f,?_,k _ b,tagged u g⟩
  rintro rfl
  exact a g

def part (c : Option P) (L : List Mark) := L.filter fun q => tag q==c

theorem mem_part {c : Option P} {q : Mark} : q∈part c L ↔ q∈L ∧ tag q=c := by
  simp [part]

theorem per_pair (h : Fixed L) (i : P) : 2≤(part (some i) L).length := by
  obtain ⟨x,y,u,e⟩ : ∃ x y : P, x≠y ∧ -(x+y)=i := by
    exact ⟨i+.a,i+.b,by cases i <;> decide⟩
  obtain ⟨q,f,t,g,ne,a,b⟩ := two_needed h u
  have l : [q,t] ⊆ part (some i) L := by
    rw [←e]
    simp only [List.cons_subset,List.nil_subset,and_true,mem_part]
    exact ⟨⟨f,a⟩,g,b⟩
  exact (show [q,t].Nodup by simp [ne]).length_le_of_subset l

theorem per_diag (h : Fixed L) : 3≤(part none L).length := by
  let T := [Mark.one .z .z,.one .a .a,.one .b .b]
  have l : T⊆part none L := by
    simp only [T,List.cons_subset,List.nil_subset,and_true,mem_part]
    exact ⟨⟨must_diag h _,rfl⟩,⟨must_diag h _,rfl⟩,must_diag h _,rfl⟩
  exact (show T.Nodup by decide).length_le_of_subset l

theorem length_all (L : List Mark) :
    (part none L).length + (part (some .z) L).length + (part (some .a) L).length +
      (part (some .b) L).length=L.length := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [part,List.filter_cons] at *
    simp at ih
    rcases e : tag q with _|(_|_|_) <;> simp <;> omega

theorem nine_min : Fixed nine ∧ nine.length=9 ∧ ∀ L, Fixed L → nine.length≤L.length := by
  refine ⟨nine_ok,rfl,?_⟩
  intro L h
  have := per_pair h .z
  have := per_pair h .a
  have := per_pair h .b
  have := per_diag h
  rw [←length_all L]
  change 9≤_
  omega

end Xinghan.Marked.Mirror
