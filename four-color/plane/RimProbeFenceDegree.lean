import RimProbeFenceHits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

lemma opposite_part (h : U ⊆ S \ K) (a : U.Nonempty) :
    (S \ (U ∪ K)) ⊆ S \ K ∧ (S \ ((S \ (U ∪ K)) ∪ K)).Nonempty := by
  constructor
  · intro i r
    obtain ⟨b,c⟩ := Finset.mem_sdiff.mp r
    exact Finset.mem_sdiff.mpr ⟨b,fun q => c (Finset.mem_union_right _ q)⟩
  obtain ⟨i,r⟩ := a
  obtain ⟨b,c⟩ := Finset.mem_sdiff.mp (h r)
  exact ⟨i,Finset.mem_sdiff.mpr ⟨b,mt Finset.mem_union.mp
    (not_or.mpr ⟨fun n => (Finset.mem_sdiff.mp n).2 (Finset.mem_union_left _ r),c⟩)⟩⟩

lemma MaximalNet.separator_degree (z : MaximalNet R S)
    (tight : exactFence R S K) (cut : separatedBy R S K) (m : x ∈ K) (t : V) :
    ∃ y ∈ K, R x y ∧ y ≠ t := by
  obtain ⟨U,d,u,g,r⟩ := cut
  obtain ⟨far,back⟩ := opposite_part d u
  have f {D : Finset V} := component_touches (U:=D) z.simple z.drawn z.names tight
  obtain ⟨_,_,_,a,_,e⟩ := f d u g r
  obtain ⟨_,_,_,b,_,j⟩ := f far g back (complement_fence z.toCriticalNet r)
  obtain ⟨v,k,h⟩ := e _ m
  obtain ⟨w,l,y⟩ := j _ m
  obtain ⟨p,q⟩ := z.fan (z.names _ _ h).2 rfl
  exact q.hit z.simple r (z.simple.back _ _ h) (z.simple.back _ _ y) (a k)
    (fun n => (Finset.mem_sdiff.mp (b l)).2 (Finset.mem_union_left _ n))
    (Finset.mem_sdiff.mp (d (a k))).2 (Finset.mem_sdiff.mp (far (b l))).2 t

lemma at_most_one_more (hx : x ∈ K) (hv : v ∈ K) (hw : w ∈ K)
    (a : x ≠ v) (b : x ≠ w) (c : v ≠ w) (k : K.card ≤ 4) :
    ∃ t, ∀ j ∈ K, j = x ∨ j = v ∨ j = w ∨ j = t := by
  let A : Finset V := {x,v,w}
  have sub : A ⊆ K := by
    intro j h
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have card : A.card = 3 := by simp [A,a,b,c]
  have z : (K \ A).card ≤ 1 := by rw [Finset.card_sdiff_of_subset sub,card];omega
  by_cases s : (K \ A).Nonempty
  · obtain ⟨t,h⟩ := s
    refine ⟨t,fun j d => ?_⟩
    by_cases p : j ∈ A
    · simp only [A,Finset.mem_insert,Finset.mem_singleton] at p
      tauto
    exact .inr (.inr (.inr (Finset.card_le_one.mp z _ (Finset.mem_sdiff.mpr ⟨d,p⟩) _ h)))
  refine ⟨x,fun j d => ?_⟩
  have p : j ∈ A := by_contra fun r => s ⟨_,Finset.mem_sdiff.mpr ⟨d,r⟩⟩
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at p
  tauto

end Frontier

end Xinghan.Plane
