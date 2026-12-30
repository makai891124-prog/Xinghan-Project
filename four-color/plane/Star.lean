import CliqueFour

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S K : Finset V} {x : V}

def ApartWithin (R : V → V → Prop) (K : Finset V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ¬ R x y

theorem star_drawn (hr : Neighbours R) (hg : Drawn R)
    (sub : K ⊆ friends R S x) :
    Drawn (quotientAdj R (gather x (insert x K))) := by
  induction K using Finset.induction_on with
  | empty => exact gather_seed hg x
  | @insert a K n ih =>
    have inside : a ∈ friends R S x := sub (Finset.mem_insert_self _ _)
    have inK : K ⊆ friends R S x := fun _ e => sub (Finset.mem_insert_of_mem e)
    have e := (friend_mem.mp inside).2
    have ne : a ∉ insert x K := fun t =>
      (Finset.mem_insert.mp t).elim (hr.diff _ _ e).symm n
    have q := grow_group (ih inK) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _) ne (hr.back _ _ e)
    rw [Finset.insert_comm]
    exact q

theorem star_repeats (z : CriticalNet R S) (hx : x ∈ S)
    (sub : K ⊆ friends R S x) (hk : K.Nonempty) (empty : ApartWithin R K) :
    ∃ f : V → Quad, ProperOn (omitAt R x) f ∧ ∀ i ∈ K, f i = f x := by
  have nx : x ∉ K := fun t => z.simple.diff _ _ (friend_mem.mp (sub t)).2 rfl
  let U := insert x K
  let u := gather x U
  have cov (i : V) (hi : i ∈ S) : u i ∈ S \ K := by
    by_cases e : i ∈ U
    · rw [show u i = x from here_gather _ _ e]
      exact Finset.mem_sdiff.mpr ⟨hx,nx⟩
    · rw [show u i = i from away_gather _ _ e]
      exact Finset.mem_sdiff.mpr ⟨hi,fun t => e (Finset.mem_insert_of_mem t)⟩
  have small : S \ K ⊂ S := by
    obtain ⟨j,hj⟩ := hk
    exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      ⟨j,(friend_mem.mp (sub hj)).1,fun e => (Finset.mem_sdiff.mp e).2 hj⟩
  have hs : CoversNames (quotientAdj R u) (S \ K) := by
    rintro _ _ ⟨_,i,j,e,rfl,rfl⟩
    exact ⟨cov _ (z.names _ _ e).1,cov _ (z.names _ _ e).2⟩
  obtain ⟨p,hp⟩ := z.smaller small (quotient_undirected z.simple u)
    (star_drawn z.simple z.drawn sub) hs
  refine ⟨p ∘ u,?_,?_⟩
  · rintro i j ⟨ni,nj,e⟩
    apply hp
    refine ⟨?_,i,j,e,rfl,rfl⟩
    have far := z.simple.diff _ _ e
    by_cases a : i ∈ U <;> by_cases b : j ∈ U
    · exact False.elim (empty i ((Finset.mem_insert.mp a).resolve_left ni)
        j ((Finset.mem_insert.mp b).resolve_left nj) e)
    · exact fun eq => nj ((away_gather _ _ b).symm.trans (eq.symm.trans (here_gather _ _ a)))
    · exact fun eq => ni ((away_gather _ _ a).symm.trans (eq.trans (here_gather _ _ b)))
    · exact fun eq => far ((away_gather _ _ a).symm.trans (eq.trans (away_gather _ _ b)))
  · intro i hi
    exact congrArg p ((here_gather x U (Finset.mem_insert_of_mem hi)).trans
      (here_gather x U (Finset.mem_insert_self _ _)).symm)

theorem star_capacity (z : CriticalNet R S) (hx : x ∈ S)
    (sub : K ⊆ friends R S x) (hk : K.Nonempty) (empty : ApartWithin R K) :
    K.card + 3 ≤ (friends R S x).card := by
  obtain ⟨f,hf,one⟩ := star_repeats z hx sub hk empty
  let B := (friends R S x \ K).image f
  have onto : (Finset.univ : Finset Quad) ⊆ insert (f x) B := by
    intro a _
    obtain ⟨i,hi,ha⟩ := cover_four z hf a
    by_cases e : i ∈ K
    · exact Finset.mem_insert.mpr (Or.inl (ha.symm.trans (one i e)))
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,e⟩,ha⟩)
  have low := Finset.card_le_card onto
  rw [Finset.card_univ,Fintype.card_fin] at low
  have inc := Finset.card_insert_le (f x) B
  have diff : B.card ≤ (friends R S x).card - K.card := by
    rw [←Finset.card_sdiff_of_subset sub]
    exact Finset.card_image_le
  omega

end Xinghan.Plane
