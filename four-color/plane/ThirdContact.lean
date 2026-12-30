import TestedParts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

lemma outside_trail (names : CoversNames R S) (nf : ¬separatedBy R S K)
    (ha : a ∈ S) (na : a ∉ K) (hb : b ∈ S) (nb : b ∉ K) :
    connect (insideEdge R (fun j => j ∉ K)) a b := by
  let rel := insideEdge R (fun j => j ∉ K)
  let U := (S \ K).filter (connect rel a)
  by_contra n
  have ua : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,na⟩,connect_refl _⟩
  have ub : b ∉ U := fun h => n (Finset.mem_filter.mp h).2
  apply nf
  refine ⟨U,Finset.filter_subset _ _,⟨_,ua⟩,⟨b,Finset.mem_sdiff.mpr
    ⟨hb,mt Finset.mem_union.mp (not_or.mpr ⟨ub,nb⟩)⟩⟩,?_⟩
  intro j hj l hl r
  by_contra p
  obtain ⟨m,h⟩ := Finset.mem_filter.mp hj
  have w : rel j l := ⟨r,(Finset.mem_sdiff.mp m).2,p⟩
  exact hl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(names _ _ r).2,p⟩,
    connect_trans h (connect_of_rel w)⟩)

theorem no_third_contact (z : AroundEdge R S x i) (xi : R x i)
    (xa : R x a) (ia : R i a) (xb : R x b) (ib : R i b)
    (xt : R x t) (it : R i t) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) : False := by
  let K : Finset V := {x,i,t}
  have na : a ∉ K := by
    simp only [K,Finset.mem_insert,Finset.mem_singleton]
    exact not_or.mpr ⟨(z.simple.diff _ _ xa).symm,not_or.mpr ⟨(z.simple.diff _ _ ia).symm,at'⟩⟩
  have nb : b ∉ K := by
    simp only [K,Finset.mem_insert,Finset.mem_singleton]
    exact not_or.mpr ⟨(z.simple.diff _ _ xb).symm,not_or.mpr ⟨(z.simple.diff _ _ ib).symm,bt⟩⟩
  have u := outside_trail z.names (z.strong t (z.names _ _ xt).2) (z.names _ _ xa).2 na
    (z.names _ _ xb).2 nb
  let Q := fun j => j = i ∨ j = t
  have h : insideEdge R Q i t := ⟨it,.inl rfl,.inr rfl⟩
  refine edge_barrier (P:=fun j => j ∉ K) (Q:=Q) z xi xa xb ia ib ab xt
    (z.simple.diff _ _ it).symm na (.inr rfl) (by simp [K]) (by simp [K])
    (not_or.mpr ⟨z.simple.diff _ _ xi,z.simple.diff _ _ xt⟩) ?_ u (connect_of_rel h)
  rintro j w (rfl|rfl) <;> apply w <;> simp [K]

end Xinghan.Plane
