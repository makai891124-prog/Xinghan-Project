import SmallCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}

/-- A simple path grown at its right end, remembering its support. -/
inductive TrailSet (R : V → V → Prop) (a : V) : V → Finset V → Prop
  | point : TrailSet R a a {a}
  | add {b c : V} {L : Finset V} :
    TrailSet R a b L → R b c → c ∉ L → TrailSet R a c (insert c L)

theorem trail_ends (p : TrailSet R a b L) : a ∈ L ∧ b ∈ L := by
  induction p with
  | point => simp
  | add _ _ _ h => exact ⟨Finset.mem_insert_of_mem h.1,Finset.mem_insert_self _ _⟩

lemma truncate_trail (p : TrailSet R a b L) (hc : c ∈ L) :
    ∃ U ⊆ L, TrailSet R a c U := by
  induction p with
  | point => exact ⟨_,Finset.Subset.refl _,(Finset.mem_singleton.mp hc).symm ▸ TrailSet.point⟩
  | @add b d L p e n h =>
    rcases Finset.mem_insert.mp hc with rfl|t
    · exact ⟨_,Finset.Subset.refl _,.add p e n⟩
    obtain ⟨U,sub,v⟩ := h t
    exact ⟨U,sub.trans (Finset.subset_insert _ _),v⟩

lemma make_trail (pa : P a) (p : connect (insideEdge R P) a b) :
    ∃ L, TrailSet R a b L ∧ ∀ i ∈ L, P i := by
  induction p with
  | refl => exact ⟨_,.point,fun _ t => (Finset.mem_singleton.mp t).symm ▸ pa⟩
  | @tail i j _ e h =>
    obtain ⟨L,p,inL⟩ := h
    by_cases t : j ∈ L
    · obtain ⟨U,sub,r⟩ := truncate_trail p t
      exact ⟨U,r,fun _ hi => inL _ (sub hi)⟩
    refine ⟨_,.add p e.1 t,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|u
    · exact e.2.2
    · exact inL _ u

lemma trail_start (p : TrailSet R a b L) (e : R c a) (n : c ∉ L) :
    TrailSet R c b (insert c L) := by
  induction p with
  | point =>
    rw [Finset.pair_comm]
    exact .add .point e (fun t => n (Finset.mem_singleton.mpr (Finset.mem_singleton.mp t).symm))
  | @add b d L _ f o h =>
    obtain ⟨ne,off⟩ := not_or.mp (mt Finset.mem_insert.mpr n)
    rw [Finset.insert_comm]
    exact .add (h off) f (mt Finset.mem_insert.mp (not_or.mpr ⟨Ne.symm ne,o⟩))

lemma trail_reverse (hr : Neighbours R) (p : TrailSet R a b L) : TrailSet R b a L := by
  induction p with
  | point => exact .point
  | add _ e o h => exact trail_start h (hr.back _ _ e) o

lemma trail_draw (hr : Neighbours R) (g : Drawn R) (p : TrailSet R a b L) : Drawn (quotientAdj R (gather a L)) := by
  induction p with
  | point => exact gather_seed g _
  | add p e o h =>
    obtain ⟨left,right⟩ := trail_ends p
    exact grow_group h left right o (hr.back _ _ e)

end Xinghan.Plane
