import RimProbeFenceDegree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

lemma triangle_not_cut (z : CriticalNet R S) (ks : K ⊆ S) (k : K.card ≤ 4)
    (hx : x ∈ K) (hv : v ∈ K) (hw : w ∈ K) (a : R x v) (b : R x w) (c : R v w) :
    ¬separatedBy R S K := by
  obtain ⟨t,r⟩ := at_most_one_more hx hv hw (z.simple.diff _ _ a)
    (z.simple.diff _ _ b) (z.simple.diff _ _ c) k
  apply no_almost_clique z ks (t:=t)
  have m (j) (d : j ∈ K.erase t) : j = x ∨ j = v ∨ j = w := by
    obtain ⟨s,l⟩ := Finset.mem_erase.mp d
    exact (r j l).imp_right (fun p => p.imp_right (fun q => q.resolve_right s))
  intro i d j e n
  rcases m _ d with rfl|rfl|rfl <;> rcases m _ e with rfl|rfl|rfl <;>
    first | exact (n rfl).elim | assumption | (apply z.simple.back; assumption)

variable [Fintype V]

lemma MaximalNet.cut_large (z : MaximalNet R S) (ks : K ⊆ S) (k : K.card ≤ 4)
    (tight : exactFence R S K) (cut : separatedBy R S K) : False := by
  by_cases m : K.Nonempty
  · obtain ⟨x,hx⟩ := m
    have f {u : V} := z.separator_degree (x:=u) tight cut
    obtain ⟨v,hv,a,_⟩ := f hx x
    obtain ⟨w,hw,b,n⟩ := f hx v
    have c : ¬R v w := fun e => triangle_not_cut z.toCriticalNet ks k hx hv hw a b e cut
    obtain ⟨t,r⟩ := at_most_one_more hx hv hw (z.simple.diff _ _ a)
      (z.simple.diff _ _ b) n.symm k
    obtain ⟨i,hi,d,h⟩ := f hv x
    obtain ⟨j,hj,e,g⟩ := f hw x
    have it : i = t := (((r _ hi).resolve_left h).resolve_left
      (z.simple.diff _ _ d).symm).resolve_left (fun l => c (l ▸ d))
    have jt : j = t := (((r _ hj).resolve_left g).resolve_left
      (fun l => c (z.simple.back _ _ (l ▸ e)))).resolve_left (z.simple.diff _ _ e).symm
    subst i j
    have p := z.no_empty_square n.symm c (z.simple.back _ _ a) d b (z.simple.back _ _ e) h.symm
    exact triangle_not_cut z.toCriticalNet ks k hx hv hi a p d cut
  obtain ⟨U,_,⟨t,_⟩,_⟩ := id cut
  exact no_almost_clique z.toCriticalNet ks (t:=t)
    (fun _ h => (m ⟨_,(Finset.mem_erase.mp h).2⟩).elim) cut

theorem MaximalNet.five_connected (z : MaximalNet R S) (ks : K ⊆ S)
    (k : K.card ≤ 4) : ¬separatedBy R S K := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    apply z.cut_large ks k
    intro J sub
    exact ih _ sub (sub.1.trans ks) ((Finset.card_le_card sub.1).trans k)

end Frontier

end Xinghan.Plane
