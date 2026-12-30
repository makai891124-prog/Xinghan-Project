import RimProbeTwoCentres

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {a₁ b₁ c₁ d₁ e₁ : V}

structure SmallCut (R : V → V → Prop) (K : Finset V) : Prop where
  edges : Neighbours R
  size : K.card = 5
  low : ∀ i ∈ K, ∀ t, ∃ y ∈ K, R i y ∧ y ≠ t
  high : ∀ i ∈ K, (friends R K i).card ≤ 2

lemma SmallCut.only (z : SmallCut R K) (p : x ∈ K) (a : v ∈ K) (b : w ∈ K)
    (e : R x v) (g : R x w) (d : v ≠ w) (t : y ∈ K) (f : R x y) :
    y = v ∨ y = w := by
  by_contra n
  obtain ⟨s,r⟩ := not_or.mp n
  exact (not_lt.mpr (z.high _ p)) (Finset.two_lt_card.mpr
    ⟨y,friend_mem.mpr ⟨t,f⟩,v,friend_mem.mpr ⟨a,e⟩,w,friend_mem.mpr ⟨b,g⟩,s,r,d⟩)

lemma SmallCut.no_triangle (z : SmallCut R K) (p : x ∈ K) (a : v ∈ K) (b : w ∈ K)
    (e : R x v) (g : R x w) (k : R v w) : False := by
  let A : Finset V := {x,v,w}
  have s : A ⊆ K := Finset.insert_subset p
    (Finset.insert_subset a (Finset.singleton_subset_iff.mpr b))
  have card : (K \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset s,z.size]
    simp [A,z.edges.diff _ _ e,z.edges.diff _ _ g,z.edges.diff _ _ k]
  obtain ⟨i,m⟩ := Finset.card_pos.mp (show 0 < (K \ A).card by omega)
  obtain ⟨q,f⟩ := Finset.mem_sdiff.mp m
  have far (j) (l : j ∈ K) (r : R i j) : j ∈ K \ A := by
    apply Finset.mem_sdiff.mpr
    refine ⟨l,fun y => f ?_⟩
    have t := z.edges.back _ _ r
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at y ⊢
    rcases y with rfl|rfl|rfl
    · exact .inr (z.only p a b e g (z.edges.diff _ _ k) q t)
    · exact (z.only a p b (z.edges.back _ _ e) k (z.edges.diff _ _ g) q t).imp_right Or.inr
    exact (z.only b p a (z.edges.back _ _ g) (z.edges.back _ _ k)
      (z.edges.diff _ _ e) q t).imp_right Or.inl
  obtain ⟨j,hj,c,_⟩ := z.low i q i
  obtain ⟨l,hl,d,ne⟩ := z.low i q j
  have t : 2 < (K \ A).card := Finset.two_lt_card.mpr ⟨i,m,j,far j hj c,l,far l hl d,
    z.edges.diff _ _ c,z.edges.diff _ _ d,ne.symm⟩
  omega

end Frontier

end Xinghan.Plane
