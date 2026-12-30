import EdgeBarrier

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}

lemma cut_iff : Fixed.Good A x f ↔ ProperOn (omitAt A.edge x) f :=
  ⟨fun p _ _ h => p _ _ ⟨h.2.2,h.1,h.2.1⟩,fun p _ _ h => p _ _ ⟨h.2.1,h.2.2,h.1⟩⟩

lemma full_cut (bad : ¬ Boundary.Colorable A.edge) (h : Fixed.Good A x f) (u : Hue) :
    ∃ j, A.edge x j ∧ f j = u := by
  by_contra no
  exact bad (Reduction.restore (k:=u) h (fun j e t => no ⟨j,e,t⟩))

lemma changed_good (h : Fixed.Good A x f) (u v : Hue) (a : V) :
    Fixed.Good A x (change A.edge x f u v a) :=
  cut_iff.mpr (change_valid (undirected_graph A) (cut_iff.mp h) _ _ _)

lemma swap_hit {C : Type} (u v k : C) (h : Equiv.swap u v k = u) : k = v :=
  (Equiv.swap_apply_self u v k).symm.trans
    ((congrArg (Equiv.swap u v) h).trans (Equiv.swap_apply_left _ _))

/-- Every other colour forces a path from the unique neighbour of its colour,
    or an exchange would remove that single occurrence. -/
lemma sole_route (bad : ¬ Boundary.Colorable A.edge)
    (h : Fixed.Good A x f) (s : soleAt A x i f) (v : Hue) :
    ∃ j, A.edge x j ∧ f j = v ∧ tied A.edge x f (f i) v i j := by
  obtain ⟨j,e,k⟩ := full_cut bad (changed_good h (f i) v i) (f i)
  rw [change] at k
  split at k
  next t =>
    refine ⟨j,e,?_,t⟩
    exact swap_hit (f i) v (f j) k
  next t =>
    have m := s _ e k
    exact False.elim (t (m.symm ▸ (show tied A.edge x f (f i) v i i from connect_refl _)))

theorem free_flanks (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (h : Fixed.Good (asGraph z.simple) x f) (s : soleAt (asGraph z.simple) x i f)
    (pa : f a = u ∨ f a = v) (nu : u ≠ f i) (nv : v ≠ f i) :
    ¬ tied R x f u v a b := by
  intro p
  obtain ⟨w,wi,wu,wv⟩ := Kempe.three_miss (f i) u v
  obtain ⟨j,e,t,q⟩ := sole_route (critical_graph z).bad h s w
  apply edge_barrier (around_critical z k.xi) k.xi k.xa k.xb k.ia k.ib ne e (fun q => wi (t.symm.trans (congrArg f q)))
    (P:=twoAt x f u v) (Q:=twoAt x f (f i) w)
    ⟨(z.simple.diff _ _ k.xa).symm,pa⟩ ⟨(z.simple.diff _ _ e).symm,.inr t⟩
    (fun c => c.1 rfl) _ (fun c => c.1 rfl) _ p q
  · exact fun c => c.2.elim (Ne.symm nu) (Ne.symm nv)
  · intro l a b
    rcases a.2 with a|a <;> rcases b.2 with b|b
    · exact nu (a.symm.trans b)
    · exact wu (b.symm.trans a)
    · exact nv (a.symm.trans b)
    · exact wv (b.symm.trans a)

end Xinghan.Plane
