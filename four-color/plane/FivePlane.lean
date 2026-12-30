import Fresh

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V}

lemma save_zero {A : Type} [Fintype A] {x : V} (hr : Neighbours R) (hs : CoversNames R S)
    (low : (friends R S x).card < Fintype.card A) (c : CanUse (omitAt R x) A) :
    CanUse R A := by
  obtain ⟨f,hf⟩ := c
  exact fresh_name hr hs hf (lt_of_le_of_lt Finset.card_image_le low)

/-- Five colours, by induction on the set of names. In the degree five
    step two nonadjacent neighbours are identified through the centre.
    Neither a chosen embedding of the smaller graph nor colours are inputs. -/
theorem plane_five (hr : Neighbours R) (hg : Drawn R)
    (hs : CoversNames R S) : CanUse R Fifth := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx,hd⟩ := low_vertex hr hg hs e
      by_cases five : (friends R S x).card = 5
      · obtain ⟨a,ha,b,hb,ne,gap⟩ := nonadjacent_five hr hg five
        obtain ⟨hn,hw,hc⟩ := two_reductions hr hg hs (friend_mem.mp ha).2
          (friend_mem.mp hb).2 ne
        exact save_one hr hs ha hb ne gap hd (ih _ (Finset.erase_ssubset hx) hn hw hc)
      · obtain ⟨hh,hw,hk⟩ := omit_smaller hr hg hs x
        exact save_zero hr hs (lt_of_le_of_ne hd five)
          (ih _ (Finset.erase_ssubset hx) hh hw hk)
    · exact ⟨fun _ => 0,fun i j t => False.elim (e ⟨i,(hs i j t).1⟩)⟩

variable [Fintype D]

abbrev Lands (G : Hypermap D) := Parts (frel G.face)

def landAt (G : Hypermap D) (x : D) : Lands G := block (frel G.face) x

def dualEdges (G : Hypermap D) (a b : Lands G) : Prop :=
  ∃ x, landAt G x = a ∧ landAt G (G.edge x) = b

theorem dual_drawing (hp : G.Planar) (h : G.Plain) :
    Drawing G (landAt G) (dualEdges G) :=
  ⟨hp,G.plain_eq h,block_eq (fconnect_sym G.faceI),fun _ _ e => e⟩

lemma dual_neighbours (hp : G.PlanarBridgeless) (h : G.Plain) :
    Neighbours (dualEdges G) := by
  constructor
  · rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨G.edge x,rfl,congrArg (landAt G) (G.plain_eq h x)⟩
  · rintro _ _ ⟨x,rfl,rfl⟩ same
    exact hp.bridgeless ⟨x,((dual_drawing hp.planar h).region _ _).mp same⟩

/-- An unconditional starting point even when no colours are supplied.
    Cubicity is not required. -/
theorem start_five (hp : G.PlanarBridgeless) (h : G.Plain) : ∃ k, Five G k := by
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  have d := dual_drawing hp.planar h
  have cover : CoversNames (dualEdges G) Finset.univ :=
    fun _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  obtain ⟨f,hf⟩ := plane_five (dual_neighbours hp h) (use_drawing d) cover
  exact ⟨f ∘ landAt G,fun x => (hf _ _ ⟨x,rfl,rfl⟩).symm,
    fun x => congrArg f (drawing_face d x)⟩

theorem start_extremal (hp : G.PlanarBridgeless) (h : G.Plain) :
    ∃ k, Five G k ∧ SmallZero G k := by
  obtain ⟨k,hk⟩ := start_five hp h
  exact least_zero hk

end Xinghan.Plane
