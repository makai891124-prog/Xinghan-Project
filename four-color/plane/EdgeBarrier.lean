import TwoContacts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}

lemma lane_end (h : fence R U (insert x (insert i L))) (hy : y ∈ U)
    (off : ∀ j, Q j → j ≠ x ∧ j ∉ L) (hi : i ∉ U)
    (path : connect (insideEdge R Q) y i) : reachesBlock R U i := by
  have go {j : V} (p : connect (insideEdge R Q) y j) : j ∈ U ∨ reachesBlock R U i := by
    induction p with
    | refl => exact .inl hy
    | @tail u v _ e ih =>
      rcases ih with b|t
      · by_cases a : v ∈ U
        · exact .inl a
        obtain ⟨n,m⟩ := off _ e.2.2
        have c := (Finset.mem_insert.mp (h _ b _ a e.1)).resolve_left n
        have k := (Finset.mem_insert.mp c).resolve_right m
        exact .inr ⟨u,b,k ▸ e.1⟩
      · exact .inr t
  exact (go path).resolve_left hi

/-- A path joining two common neighbours of an edge, avoiding its endpoints,
    cannot pass a second route from i to a third neighbour of x. -/
theorem edge_barrier (z : AroundEdge R S x i)
    (xi : R x i) (xa : R x a) (xb : R x b) (ia : R i a) (ib : R i b)
    (ab : a ≠ b) (xy : R x y) (yi : y ≠ i)
    (pa : P a) (qy : Q y) (px : ¬ P x) (pi : ¬ P i) (qx : ¬ Q x)
    (apart : ∀ j, P j → Q j → False)
    (p : connect (insideEdge R P) a b) (q : connect (insideEdge R Q) i y) :
    False := by
  let T := fun j => P j ∧ j ∈ S
  have r : connect (insideEdge R T) a b :=
    connect_mono (fun u v e => ⟨e.1,⟨e.2.1,(z.names _ _ e.1).1⟩,
      e.2.2,(z.names _ _ e.1).2⟩) p
  obtain ⟨L,l,h⟩ := make_trail ⟨pa,(z.names _ _ xa).2⟩ r
  have inS : L ⊆ S := fun _ t => (h _ t).2
  have off (j : V) (t : Q j) : j ≠ x ∧ j ∉ L :=
    ⟨fun e => qx (e ▸ t),fun u => apart _ (h _ u).1 t⟩
  have ax (j : V) (t : j ∈ L) : j ≠ x ∧ j ≠ i := by
    have m := (h _ t).1
    exact ⟨fun e => px (e ▸ m),fun e => pi (e ▸ m)⟩
  have nk : y ∉ insert x (insert i L) := mt Finset.mem_insert.mp
    (not_or.mpr ⟨(off _ qy).1,mt Finset.mem_insert.mp (not_or.mpr ⟨yi,(off _ qy).2⟩)⟩)
  obtain ⟨U,hit,side,draw,f⟩ := gather_component z.simple z.drawn z.names (z.names _ _ xy).2 nk
  have nx : x ∉ U := fun t => (Finset.mem_sdiff.mp (side t)).2 (Finset.mem_insert_self _ _)
  have ni : i ∉ U := fun t => (Finset.mem_sdiff.mp (side t)).2
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have away (j : V) (t : j ∈ L) : j ∉ U :=
    fun m => (Finset.mem_sdiff.mp (side m)).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem t))
  have seen := lane_end f hit off ni (along_back z.simple q)
  let A := quotientAdj R (gather y U)
  have hr := quotient_undirected z.simple (gather y U)
  have fx := away_gather y U nx
  have fi := away_gather y U ni
  have fa := away_gather y U (away _ (trail_ends l).1)
  have fb := away_gather y U (away _ (trail_ends l).2)
  have contact (j : V) (hj : j ∉ U) (m : reachesBlock R U j) : A y j := by
    obtain ⟨w,hw,e⟩ := m
    exact ⟨fun t => hj (t ▸ hit),w,j,e,here_gather _ _ hw,away_gather _ _ hj⟩
  have live : TrailSet A a b L := trail_lift l (fun u hu v hv =>
    fixed_edge z.simple (away_gather _ _ (away _ hu)) (away_gather _ _ (away _ hv)))
  apply split_five (S:=L) hr draw (fixed_edge z.simple fx fi xi)
    (fixed_edge z.simple fx fa xa) (fixed_edge z.simple fx fb xb)
    (fixed_edge z.simple fi fa ia) (fixed_edge z.simple fi fb ib)
    (hr.back _ _ (contact x nx ⟨y,hit,z.simple.back _ _ xy⟩)) (hr.back _ _ (contact _ ni seen))
  · exact fun j t => ⟨(ax _ t).1,(ax _ t).2,fun m => away _ t (m.symm ▸ hit)⟩
  · obtain ⟨u,hu,v,hv,d,o,w⟩ :=
      two_contacts z xi inS side ⟨y,hit⟩ f ax (trail_ends l).1 (trail_ends l).2 ab
    exact split_trail live ⟨u,hu,v,hv,d,contact u (away _ hu) o,contact v (away _ hv) w⟩

end Xinghan.Plane
