import TwoGathers

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}

/-- Only this edge needs to resist separators of size at most three. -/
structure AroundEdge (R : V → V → Prop) (S : Finset V) (x i : V) : Prop where
  simple : Neighbours R
  drawn : Drawn R
  names : CoversNames R S
  strong : ∀ t ∈ S, ¬ separatedBy R S {x,i,t}

theorem around_critical (z : CriticalNet R S) (xi : R x i) : AroundEdge R S x i := by
  refine ⟨z.simple,z.drawn,z.names,?_⟩
  intro t ht
  have all : CompleteWithin R (({x,i,t} : Finset V).erase t) := by
    intro j hj k hk jk
    have q (u : V) (h : u ∈ ({x,i,t} : Finset V).erase t) : u = x ∨ u = i := by
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at h
      tauto
    rcases q j hj with rfl|rfl <;> rcases q k hk with rfl|rfl
    · exact False.elim (jk rfl)
    · exact xi
    · exact z.simple.back _ _ xi
    · exact False.elim (jk rfl)
  obtain ⟨xs,is⟩ := z.names _ _ xi
  apply no_almost_clique z (Finset.insert_subset xs
    (Finset.insert_subset is (Finset.singleton_subset_iff.mpr ht))) all

def reachesBlock (R : V → V → Prop) (U : Finset V) (a : V) := ∃ i ∈ U, R i a

lemma contact_cannot_be_single (z : AroundEdge R S x i) (_xi : R x i)
    (sub : L ⊆ S) (side : U ⊆ S \ insert x (insert i L)) (hu : U.Nonempty)
    (f : fence R U (insert x (insert i L))) (ax : ∀ j ∈ L, j ≠ x ∧ j ≠ i)
    (ht : t ∈ L) (hb : b ∈ L) (ne : b ≠ t)
    (only : ∀ j ∈ L, reachesBlock R U j → j = t) : False := by
  apply z.strong t (sub ht)
  have ss : ({x,i,t} : Finset V) ⊆ insert x (insert i L) :=
    Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr ht))
  refine ⟨U,?_,hu,⟨b,Finset.mem_sdiff.mpr ⟨sub hb,?_⟩⟩,?_⟩
  · intro u e
    obtain ⟨a,h⟩ := Finset.mem_sdiff.mp (side e)
    exact Finset.mem_sdiff.mpr ⟨a,mt (@ss u) h⟩
  · intro e
    rcases Finset.mem_union.mp e with u|p
    · exact (Finset.mem_sdiff.mp (side u)).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb))
    · simp only [Finset.mem_insert,Finset.mem_singleton,(ax _ hb).1,(ax _ hb).2,ne,
        or_self] at p
  · intro u h j n r
    have e := f _ h _ n r
    simp only [Finset.mem_insert] at e
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact e.imp_right (fun a => a.imp_right (fun t => only _ t ⟨u,h,r⟩))

theorem two_contacts (z : AroundEdge R S x i) (xi : R x i)
    (sub : L ⊆ S) (side : U ⊆ S \ insert x (insert i L)) (hu : U.Nonempty)
    (f : fence R U (insert x (insert i L))) (ax : ∀ j ∈ L, j ≠ x ∧ j ≠ i)
    (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) :
    ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ reachesBlock R U i ∧ reachesBlock R U j := by
  have first : ∃ t ∈ L, reachesBlock R U t := by
    by_contra no
    exact contact_cannot_be_single z xi sub side hu f ax ha hb ne.symm
      (fun j t e => False.elim (no ⟨j,t,e⟩))
  obtain ⟨c,hc,k⟩ := first
  by_contra n
  have only (j : V) (hj : j ∈ L) (p : reachesBlock R U j) : j = c := by
    by_contra t
    exact n ⟨j,hj,c,hc,t,p,k⟩
  by_cases e : a = c
  · exact contact_cannot_be_single z xi sub side hu f ax hc hb (e ▸ ne.symm) only
  · exact contact_cannot_be_single z xi sub side hu f ax hc ha e only

end Xinghan.Plane
