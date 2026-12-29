import FifteenRibbonSwitch

/-!
固定中心和已经处理过的代表。尚未处理的一组可独立翻转，固定条件完全保留。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

def row (fs : List (Star E)) (M L : List E) (b : E → P) :=
  inspect (L++M) b (test fs)

def Fixes (L : List E) (b c : E → P) := ∀ y ∈ L, b y=c y

omit [DecidableEq E] in
theorem info (g : Realizes fs M b) (h : row fs M L b c ≠ 0) :
    Realizes fs M c ∧ Fixes L b c := by
  obtain ⟨p,u⟩ := inspect_nz _ _ _ _ h
  refine ⟨⟨(test_live ..).2 p,fun e t => ?_⟩,fun e i => (u e (List.mem_append_left _ i)).symm⟩
  exact (u e (List.mem_append_right _ t)).trans (g.2 _ t)

omit [DecidableEq E] in
theorem accepted (g : Realizes fs M b) (e : Realizes fs M c) (a : Fixes L b c) :
    row fs M L b c=1 := by
  rw [row,inspect_at _ _ _ _ _,test_ok _ _ e.1]
  intro y t
  rcases List.mem_append.mp t with i|i
  · exact (a y i).symm
  exact (e.2 y i).trans (g.2 y i).symm

omit [DecidableEq E] in
theorem reject (g : Realizes fs M b)
    (h : ¬(Realizes fs M c ∧ Fixes L b c)) : row fs M L b c=0 :=
  Classical.byContradiction (fun e => h (info g e))

omit [DecidableEq E] in
theorem slot_filter (g : Realizes fs M b) (x : E) (L : List E) (c : E → P) :
    row fs M (x::L) b c=if c x=b x then row fs M L b c else 0 := by
  by_cases h : row fs M (x::L) b c=0
  · rw [h]
    split
    · rename_i e
      symm
      apply reject g
      rintro ⟨p,t⟩
      have u : Fixes (x::L) b c := by
        intro y a
        rcases List.mem_cons.mp a with rfl|i
        · exact e.symm
        exact t y i
      exact one_nz ((accepted g p u).symm.trans h)
    rfl
  obtain ⟨p,t⟩ := info g h
  rw [accepted g p t,ite_eq_left (t _ List.mem_cons_self).symm]
  exact (accepted g p (L:=L) (fun y a => t y (List.mem_cons_of_mem _ a))).symm

def Clear (fs : List (Star E)) (M : List E) (x : E) (L : List E) :=
  ∀ y ∈ L, ¬Group fs M x y

theorem stays (m : Matching fs M) (g : Realizes fs M b) (u : Active fs M x)
    (a : Clear fs M x L) (c : E → P) :
    row fs M L b (flip fs M x c)=row fs M L b c := by
  have f (c : E → P) (e : row fs M L b c≠0) : row fs M L b (flip fs M x c)=1 := by
    obtain ⟨t,h⟩ := info g e
    apply accepted g (valid_switch m u t)
    intro y k
    rw [flip_no (a y k),h y k]
  by_cases z : row fs M L b c=0
  · rw [z]
    apply Classical.byContradiction
    intro v
    have q := f _ v
    rw [twice,z] at q
    exact one_nz q.symm
  obtain ⟨v,h⟩ := info g z
  rw [f _ z,accepted g v h]

end Xinghan.Marked.Ribbon
