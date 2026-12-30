import SidePaint

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

lemma sew_sides (z : CriticalNet R S) (h : fence R U K)
    (left : sidePaint R U K) (right : sidePaint R (S \ (U ∪ K)) K) : False := by
  obtain ⟨f,hf,lf⟩ := left
  obtain ⟨g,hg,rg⟩ := right
  obtain ⟨p,hp,names⟩ := match_names hf hg
  let c := fun i => if i ∈ U then p (g i) else f i
  have inU (i : V) (hi : i ∈ U) : i ∉ S \ (U ∪ K) :=
    fun v => (Finset.mem_sdiff.mp v).2 (Finset.mem_union_left _ hi)
  have cross (i j : V) (a : i ∈ U) (b : j ∉ U) (r : R i j) : c i ≠ c j := by
    have hj := h _ a _ b r
    have jp : j ∉ S \ (U ∪ K) := fun v =>
      (Finset.mem_sdiff.mp v).2 (Finset.mem_union_right _ hj)
    simp only [c,ite_eq_left a,ite_eq_right b,←names j hj]
    exact fun e => rg _ _ (inU i a) jp r (hp e)
  apply z.failure
  refine ⟨c,fun i j r => ?_⟩
  by_cases a : i ∈ U <;> by_cases b : j ∈ U
  · simp only [c,ite_eq_left a,ite_eq_left b]
    exact fun e => rg _ _ (inU i a) (inU j b) r (hp e)
  · exact cross i j a b r
  · exact (cross j i b a (z.simple.back _ _ r)).symm
  · simp only [c,ite_eq_right a,ite_eq_right b]
    exact lf i j a b r

/-- A separator that becomes a clique on deleting at most one vertex is impossible.
    In particular no set of three vertices containing an edge disconnects the support. -/
theorem no_almost_clique (z : CriticalNet R S) (ks : K ⊆ S)
    (h : CompleteWithin R (K.erase t)) : ¬ separatedBy R S K := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    have tight : exactFence R S K := by
      intro J sub
      apply ih _ sub (sub.1.trans ks)
      intro i a j b
      have small : J.erase t ⊆ K.erase t := Finset.erase_subset_erase t sub.1
      exact h _ (small a) _ (small b)
    rintro ⟨U,side,hu,hv,gate⟩
    by_cases tk : t ∈ K
    · have right : S \ (U ∪ K) ⊆ S \ K := by
        intro i hi
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨a,fun q => b (Finset.mem_union_right _ q)⟩
      have back : (S \ (S \ (U ∪ K) ∪ K)).Nonempty := by
        obtain ⟨x,hx⟩ := hu
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (side hx)
        exact ⟨x,Finset.mem_sdiff.mpr ⟨a,mt Finset.mem_union.mp
          (not_or.mpr ⟨fun n => (Finset.mem_sdiff.mp n).2 (Finset.mem_union_left _ hx),b⟩)⟩⟩
      exact sew_sides z gate (paint_far z ks tight side hu hv gate tk h)
        (paint_far z ks tight right hv back (complement_fence z gate) tk h)
    · rw [Finset.erase_eq_of_notMem tk] at h
      obtain ⟨x,hx⟩ := hu
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (side hx)
      obtain ⟨y,hy⟩ := hv
      obtain ⟨c,d⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨p,q⟩ := not_or.mp (mt Finset.mem_union.mpr d)
      exact clique_barrier z a c hx p h b q gate

end Xinghan.Plane
