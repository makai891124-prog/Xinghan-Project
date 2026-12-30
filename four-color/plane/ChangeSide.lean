import FreeFlanks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}

lemma change_avoid {C : Type} (R : V → V → Prop) (x a j : V) (g : V → C)
    {u v l : C} (nu : u ≠ l) (nv : v ≠ l) :
    change R x g u v a j = l ↔ g j = l := by
  rw [change]
  split
  · have e := Equiv.swap_apply_of_ne_of_ne (Ne.symm nu) (Ne.symm nv)
    exact ⟨fun t => (Equiv.swap u v).injective (t.trans e.symm),
      fun t => (congrArg (Equiv.swap u v) t).trans e⟩
  · rfl

lemma change_back {C : Type} (R : V → V → Prop) (x a : V) (g : V → C) (u v : C) :
    change R x (change R x g u v a) v u a = g := by
  have eq (w : V → C) : change R x w v u a = change R x w u v a := by
    have m : twoAt x w v u = twoAt x w u v := by
      funext i
      exact propext (and_congr_right (fun _ => or_comm))
    funext i
    rw [change,change,tied,tied,m,Equiv.swap_comm v u]
  rw [eq,undo_change]

def carries (A : Reduction.Graph V) (x i : V) (f : V → Hue) :=
  Fixed.Good A x f ∧ soleAt A x i f

lemma carries_on (h : carries A x i f) (nu : u ≠ f i) (nv : v ≠ f i) (j : V) :
    carries A x i (change A.edge x f u v j) := by
  refine ⟨changed_good h.1 _ _ _,?_⟩
  intro k e t
  have m := change_avoid A.edge x j i f nu nv
  exact h.2 k e ((change_avoid A.edge x j k f nu nv).mp (t.trans (m.mpr rfl)))

lemma edge_off (k : Shared A x i a b) (h : carries A x i f) :
    f a ≠ f i ∧ f b ≠ f i := by
  have n := undirected_graph A
  exact ⟨fun e => (n.diff _ _ k.ia) (h.2 _ k.xa e).symm,
    fun e => (n.diff _ _ k.ib) (h.2 _ k.xb e).symm⟩

def change_side (R : V → V → Prop) (x a : V) (d : (V → Hue) × Hue) : (V → Hue) × Hue :=
  (change R x d.1 (d.1 a) d.2 a,d.1 a)

lemma side_twice (R : V → V → Prop) (x a : V) (d : (V → Hue) × Hue) :
    change_side R x a (change_side R x a d) = d := by
  rcases d with ⟨f,v⟩
  simp only [change_side,change_first R x v (f:=f) (a:=a) rfl,change_back]

theorem side_values (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (h : carries (asGraph z.simple) x i f) (nv : v ≠ f i) :
    let g := change R x f (f a) v a
    g a = v ∧ g b = f b ∧ (∀ j, g j = f i ↔ f j = f i) ∧ carries (asGraph z.simple) x i g := by
  have u := (edge_off k h).1
  have o := free_flanks z k ne h.1 h.2 (.inl rfl) u nv
  exact ⟨change_first _ _ _ rfl,ite_eq_right o,fun j => change_avoid R x a j f u nv,
    carries_on h u nv _⟩

end Xinghan.Plane
