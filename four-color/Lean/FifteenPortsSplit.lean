import FifteenPortsDepend

/-!
任意三价表，在三值算术里要么三边之和都能独立指定，要么能将部分顶点分成两堆，使两边之和对所有边赋值完全一致。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

theorem peel_relation (p : Linear h) (t : Dependent h f) :
    ∃ U V Z : List (Star E), f.Perm (U++V++Z) ∧
      ∀ x,h x + lump U x=lump V x := by
  induction f generalizing h with
  | nil =>
    refine ⟨[],[],[],List.Perm.refl _,?_⟩
    intro x
    rw [t _ (by simp [silent]),pz]
  | cons v f ih =>
    rcases dep_step p t with g|g|g
    · obtain ⟨U,V,Z,q,u⟩ := ih p g
      exact ⟨U,V,v::Z,List.perm_cons_append_cons _ q,u⟩
    · obtain ⟨U,V,Z,q,u⟩ := ih (lin_plus p (linear_total v)) g
      refine ⟨v::U,V,Z,List.Perm.cons _ q,?_⟩
      intro x
      rw [lump_cons,← assocp]
      exact u x
    · obtain ⟨U,V,Z,q,u⟩ := ih (lin_plus p (lin_minus (linear_total v))) g
      rw [List.append_assoc] at q
      refine ⟨U,v::V,Z,?_,?_⟩
      · rw [List.append_assoc]
        exact List.perm_cons_append_cons _ q
      intro x
      rw [lump_cons,← u x]
      rw [← assocp,← assocp,addp (total v x) (h x),assocp (h x) (total v x),pn,zp]

def Rival (f : List (Star E)) :=
  ∃ U V Z : List (Star E), f.Perm (U++V++Z) ∧ U≠[] ∧ ∀ x,lump U x=lump V x

theorem free_or_rival (f : List (Star E)) [DecidableEq E] :
    Basis (names f) (f.map total) ∨ Rival f := by
  induction f with
  | nil => exact Or.inl (empty_basis _)
  | cons v f ih =>
    rcases ih with b|b
    · by_cases z : Dependent (total v) f
      · obtain ⟨U,V,Z,q,u⟩ := peel_relation (linear_total v) z
        exact .inr ⟨v::U,V,Z,List.Perm.cons _ q,by simp,fun x => by rw [lump_cons,u]⟩
      have k : ∃ x,silent (f.map total) x ∧ total v x≠.z := by
        apply Classical.byContradiction
        exact fun u => z (fun x w => Classical.byContradiction (fun r => u ⟨x,w,r⟩))
      obtain ⟨x,m,a⟩ := k
      have u : Basis (names (v::f)) (f.map total) := by
        refine ⟨b.1,?_⟩
        intro h o
        obtain ⟨w,i,rfl⟩ := List.mem_map.mp o
        exact ⟨linear_total _,(support_three (List.mem_cons_of_mem v i)).1⟩
      exact .inl (insert_form u (linear_total v)
        (support_three (f:=v::f) List.mem_cons_self).1 m a)
    · obtain ⟨U,V,Z,q,k,u⟩ := b
      exact .inr ⟨U,V,v::Z,List.perm_cons_append_cons _ q,k,u⟩

end Xinghan.Marked.Ports
