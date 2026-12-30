import RimProbeCutTriangle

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

lemma five_positions (h : K.card = 5) (a : x ∈ K) (b : v ∈ K) (c : w ∈ K)
    (d : y ∈ K) (e : t ∈ K) (xv : x ≠ v) (xw : x ≠ w) (xy : x ≠ y) (xt : x ≠ t)
    (vw : v ≠ w) (vy : v ≠ y) (vt : v ≠ t) (wy : w ≠ y) (wt : w ≠ t) (yt : y ≠ t) :
    K = {x,v,w,y,t} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset a
    (Finset.insert_subset b (Finset.insert_subset c (Finset.insert_subset d
      (Finset.singleton_subset_iff.mpr e)))))
  simp [h,xv,xw,xy,xt,vw,vy,vt,wy,wt,yt]

lemma SmallCut.chain (h : SmallCut R K) [Fintype V] (z : MaximalNet R S)
    (m : x ∈ K) :
    ∃ v w y t, K = {x,v,w,y,t} ∧ R x v ∧ R v w ∧ R w y ∧ R y t ∧ R t x := by
  obtain ⟨v,a,e,_⟩ := h.low x m x
  obtain ⟨t,b,f,tv⟩ := h.low x m v
  obtain ⟨w,c,g,wx⟩ := h.low v a x
  obtain ⟨y,d,k,yx⟩ := h.low t b x
  have no : ¬R v t := h.no_triangle m a b e f
  have wt : w ≠ t := fun q => no (q ▸ g)
  have yv : y ≠ v := fun q => no (h.edges.back _ _ (q ▸ k))
  have no_wt : ¬R w t := by
    intro p
    have r := z.no_empty_square wx.symm (fun q => h.no_triangle m a c e q g)
      e f g (h.edges.back _ _ p) tv.symm
    exact no r
  have wy : w ≠ y := fun q => no_wt (h.edges.back _ _ (q.symm ▸ k))
  have card := five_positions h.size m a c d b (h.edges.diff _ _ e) wx.symm yx.symm
    (h.edges.diff _ _ f) (h.edges.diff _ _ g) yv.symm tv.symm wy wt (h.edges.diff _ _ k).symm
  refine ⟨v,w,y,t,card,e,g,?_,h.edges.back _ _ k,h.edges.back _ _ f⟩
  obtain ⟨r,l,p,rn⟩ := h.low w c v
  rw [card] at l
  simp only [Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with rfl|rfl|rfl|rfl|rfl
  · exact (h.no_triangle m a c e (h.edges.back _ _ p) g).elim
  · exact (rn rfl).elim
  · exact (h.edges.diff _ _ p rfl).elim
  · exact p
  exact (no_wt p).elim

end Frontier

end Xinghan.Plane
