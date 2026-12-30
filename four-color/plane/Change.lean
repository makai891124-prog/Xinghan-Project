import PentagonCross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {C : Type} {x a i j : V} {u v : C} {f : V → C}

def twoAt (x : V) (f : V → C) (u v : C) (i : V) := i ≠ x ∧ (f i = u ∨ f i = v)

def tied (R : V → V → Prop) (x : V) (f : V → C) (u v : C) (i j : V) :=
  connect (insideEdge R (twoAt x f u v)) i j

def change (R : V → V → Prop) (x : V) (f : V → C) (u v : C) (a i : V) :=
  if tied R x f u v a i then Equiv.swap u v (f i) else f i

lemma change_first (R : V → V → Prop) (x : V) (v : C) (h : f a = u) :
    change R x f u v a a = v := by
  rw [change,ite_eq_left (show tied R x f u v a a from connect_refl _),h,Equiv.swap_apply_left]

lemma change_fixed (R : V → V → Prop) (x a : V) (hu : f i ≠ u) (hv : f i ≠ v) :
    change R x f u v a i = f i := by
  rw [change,Equiv.swap_apply_of_ne_of_ne hu hv,ite_self]

lemma peer_step (hr : Neighbours R) (e : insideEdge R (twoAt x f u v) i j) :
    tied R x f u v a i ↔ tied R x f u v a j :=
  ⟨fun h => connect_trans h (connect_of_rel e),
   fun h => connect_trans h (along_back hr (connect_of_rel e))⟩

lemma swap_collision (ne : f i ≠ f j) (e : omitAt R x i j)
    (h : Equiv.swap u v (f i) = f j) : insideEdge R (twoAt x f u v) i j := by
  have p : f i = u ∨ f i = v := by
    by_contra no
    obtain ⟨a,b⟩ := not_or.mp no
    exact ne ((Equiv.swap_apply_of_ne_of_ne a b).symm.trans h)
  refine ⟨e.2.2,⟨e.1,p⟩,e.2.1,?_⟩
  rw [←h]
  rcases p with p|p
  · exact Or.inr (by rw [p,Equiv.swap_apply_left])
  · exact Or.inl (by rw [p,Equiv.swap_apply_right])

theorem change_valid (hr : Neighbours R) (hf : ProperOn (omitAt R x) f) (u v : C) (a : V) :
    ProperOn (omitAt R x) (change R x f u v a) := by
  intro i j e
  have diff := hf i j e
  rw [change,change]
  split <;> split
  · exact fun h => diff ((Equiv.swap _ _).injective h)
  · rename_i p q
    exact fun h => q ((peer_step hr (swap_collision diff e h)).mp p)
  · rename_i p q
    exact fun h => p ((peer_step hr (swap_collision diff.symm
      ⟨e.2.1,e.1,hr.back _ _ e.2.2⟩ h.symm)).mp q)
  · exact diff

lemma in_pair_swap (u v w : C) :
    (Equiv.swap u v w = u ∨ Equiv.swap u v w = v) ↔ (w = u ∨ w = v) := by
  by_cases a : w = u
  · simp only [a,Equiv.swap_apply_left,or_true,true_or]
  by_cases b : w = v
  · simp only [b,Equiv.swap_apply_right,or_true,true_or]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

lemma same_pair (R : V → V → Prop) (x : V) (f : V → C) (u v : C) (a : V) :
    twoAt x (change R x f u v a) u v = twoAt x f u v := by
  ext i
  unfold twoAt change
  split
  · rw [in_pair_swap]
  · rfl

theorem undo_change (R : V → V → Prop) (x : V) (f : V → C) (u v : C) (a : V) :
    change R x (change R x f u v a) u v a = f := by
  funext i
  rw [change, tied, same_pair, change, tied]
  split
  · exact Equiv.swap_apply_self _ _ _
  · rfl

end Xinghan.Plane
