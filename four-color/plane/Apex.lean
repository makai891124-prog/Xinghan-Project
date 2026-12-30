import Shrink

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V} {P Q : V → Prop} {x a b c d e : V}

theorem exclude_five (hr : Neighbours R) (g : Drawn R)
    (xa : R x a) (xb : R x b) (xc : R x c) (xd : R x d)
    (ab : R a b) (ac : R a c) (ad : R a d) (bc : R b c) (bd : R b d) (cd : R c d) :
    False := by
  have three : ({b,c,d} : Finset V).card = 3 := Finset.card_eq_three.mpr
    ⟨b,c,d,hr.diff _ _ bc,hr.diff _ _ bd,hr.diff _ _ cd,rfl⟩
  have four : ({a,b,c,d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem,three]
    simp only [Finset.mem_insert,Finset.mem_singleton,hr.diff _ _ ab,hr.diff _ _ ac,hr.diff _ _ ad,
      or_self,not_false_eq_true]
  have five : ({x,a,b,c,d} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem,four]
    simp only [Finset.mem_insert,Finset.mem_singleton,hr.diff _ _ xa,hr.diff _ _ xb,
      hr.diff _ _ xc,hr.diff _ _ xd,or_self,not_false_eq_true]
  have all : CompleteWithin R {x,a,b,c,d} := by
    apply full_add hr
    · apply full_add hr
      · apply full_add hr
        · apply full_add hr
          · intro i hi j hj ne
            exact False.elim (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))
          · simpa only [Finset.mem_singleton,forall_eq] using cd
        · simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro bc bd
      · simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using
          And.intro ab (And.intro ac ad)
    · simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using
        And.intro xa (And.intro xb (And.intro xc xd))
  obtain ⟨i,hi,j,hj,ne,no⟩ := nonadjacent_five hr g five
  exact no (all _ hi _ hj ne)

lemma fixed_edge (hr : Neighbours R) {m : V → V} {i j : V}
    (a : m i = i) (b : m j = j) (r : R i j) : quotientAdj R m i j :=
  ⟨hr.diff _ _ r,i,j,r,a,b⟩

theorem square_pass (hr : Neighbours R) (g : Drawn R) (hs : CoversNames R S)
    (xa : R x a) (xb : R x b) (xc : R x c) (xd : R x d)
    (ab : R a b) (bc : R b c) (cd : R c d) (da : R d a) (ac : R a c)
    (bd : b ≠ d) (qb : Q b) (nx : ¬Q x) (na : ¬Q a) (nc : ¬Q c)
    (q : connect (insideEdge R Q) b d) : False := by
  obtain ⟨m,h,_,mb,md,w,_,hit⟩ := shrink_path hr g hs (hs _ _ xb).2 bd qb q
  have mx := w _ nx
  have ma := w _ na
  have mc := w _ nc
  exact exclude_five (quotient_undirected hr _) h
    (fixed_edge hr mx ma xa) (fixed_edge hr mx mb xb)
    (fixed_edge hr mx mc xc) (fixed_edge hr mx md xd)
    (fixed_edge hr ma mb ab) (fixed_edge hr ma mc ac)
    (fixed_edge hr ma md (hr.back _ _ da)) (fixed_edge hr mb mc bc) hit
    (fixed_edge hr mc md cd)

end Xinghan.Plane
