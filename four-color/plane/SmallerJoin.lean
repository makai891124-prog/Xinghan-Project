import WheelTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

def joinedGraph (R : V → V → Prop) (x a b : V) :=
  quotientAdj (omitAt R x) (pinch x a b)

lemma join_equal (x a b : V) : pinch x a b a = pinch x a b b := by
  rw [pinch_eq,pinch_eq,ite_eq_left (Or.inr rfl : b = x ∨ b = b)]
  simp

lemma joined_smaller (r : Neighbours R) (d : Drawn R) (s : CoversNames R S)
    (u : R x a) (v : R x b) : Neighbours (joinedGraph R x a b) ∧
      Drawn (joinedGraph R x a b) ∧ CoversNames (joinedGraph R x a b) (S.erase x) := by
  have xa := r.diff _ _ u
  have g : Drawn (quotientAdj R (pinch x a b)) := by
    by_cases m : a = b
    · subst b
      have j : pinch x a a = fuse x a := by
        ext i
        rw [pinch_eq,fuse]
        by_cases p : i = a <;> simp [p]
      rw [j]
      exact collapse_edge d u xa
    · exact (two_reductions r d s u v m).2.1
  have h := omit_smaller r d s x
  refine ⟨quotient_undirected h.1 _,fewer_edges g ?_,?_⟩
  · rintro j k ⟨n,y,z,m,t,q⟩
    exact ⟨n,y,z,m.2.2,t,q⟩
  · rintro _ _ ⟨_,y,z,m,rfl,rfl⟩
    have p := (s _ _ u).2
    exact ⟨pinch_in p xa b (s _ _ m.2.2).1,pinch_in p xa b (s _ _ m.2.2).2⟩

lemma joined_supplies (r : Neighbours R) (gap : ¬R a b)
    (p : ProperOn (joinedGraph R x a b) f) :
    ProperOn (omitAt R x) (f ∘ pinch x a b) ∧
      (f ∘ pinch x a b) a = (f ∘ pinch x a b) b := by
  refine ⟨?_,congrArg f (join_equal _ _ _)⟩
  intro j k t
  exact p _ _ ⟨pinch_keeps r t.1 t.2.1 gap t.2.2,j,k,t,rfl,rfl⟩

def residual (x a b j : V) := j ≠ x ∧ j ≠ a ∧ j ≠ b

lemma residual_fixed (w : residual x a b i) : pinch x a b i = i := by
  rw [pinch_eq,ite_eq_right (not_or.mpr ⟨w.1,w.2.2⟩)]

lemma residual_edge (u : residual x a b i) (v : residual x a b l) (r : Neighbours R)
    (t : R i l) : joinedGraph R x a b i l :=
  ⟨r.diff _ _ t,i,l,⟨u.1,v.1,t⟩,residual_fixed u,residual_fixed v⟩

lemma residual_only (u : residual x a b i) (v : residual x a b l)
    (t : joinedGraph R x a b i l) : R i l := by
  have fixed (j k : V) (n : residual x a b k) (s : pinch x a b j = k) : j = k := by
    rw [pinch_eq] at s
    split at s
    · exact False.elim (n.2.1 s.symm)
    · exact s
  obtain ⟨_,j,k,d,p,q⟩ := t
  rw [←fixed _ _ u p,←fixed _ _ v q]
  exact d.2.2

end Xinghan.Plane
