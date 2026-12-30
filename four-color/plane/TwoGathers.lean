import SplitTrail

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}

lemma two_gathers (hr : Neighbours R) (g : Drawn R)
    (p : TrailSet R a c L) (q : TrailSet R d b M) (apart : ∀ i ∈ L, i ∉ M) :
    Drawn (quotientAdj R (gather b M ∘ gather a L)) := by
  let T := quotientAdj R (gather a L)
  have free (i : V) (hi : i ∈ M) : gather a L i = i :=
    away_gather _ _ (fun h => apart _ h hi)
  have along : TrailSet T d b M := trail_lift q (fun i hi j hj =>
    fixed_edge hr (free i hi) (free j hj))
  have ht := quotient_undirected hr (gather a L)
  apply fewer_edges (trail_draw ht (trail_draw hr g p) (trail_reverse ht along))
  rintro _ _ ⟨n,i,j,e,rfl,rfl⟩
  exact ⟨n,gather a L i,gather a L j,⟨fun h => n (congrArg (gather b M) h),
    i,j,e,rfl,rfl⟩,rfl,rfl⟩

theorem split_five (hr : Neighbours R) (g : Drawn R)
    (xi : R x i) (xa : R x a) (xb : R x b) (ia : R i a) (ib : R i b)
    (xy : R x y) (iy : R i y)
    (off : ∀ v ∈ S, v ≠ x ∧ v ≠ i ∧ v ≠ y)
    (split : SplitTrail R a b S (R y)) : False := by
  obtain ⟨L,M,c,d,sl,sm,apart,p,q,e,⟨u,lu,yu⟩,v,mv,yv⟩ := split
  let m := gather b M ∘ gather a L
  have left (j : V) (hj : j ∈ L) : m j = a := by
    rw [show m j = gather b M (gather a L j) from rfl,
      here_gather _ _ hj,away_gather _ _ (apart _ (trail_ends p).1)]
  have right (j : V) (hj : j ∈ M) : m j = b := by
    have no : j ∉ L := fun t => apart _ t hj
    rw [show m j = gather b M (gather a L j) from rfl,
      away_gather _ _ no,here_gather _ _ hj]
  have still (j : V) (hj : j ∉ S) : m j = j := by
    rw [show m j = gather b M (gather a L j) from rfl,
      away_gather _ _ (mt (@sl j) hj),away_gather _ _ (mt (@sm j) hj)]
  have fx := still x (fun t => (off _ t).1 rfl)
  have fi := still i (fun t => (off _ t).2.1 rfl)
  have fy := still y (fun t => (off _ t).2.2 rfl)
  have fa := left _ (trail_ends p).1
  have fb := right _ (trail_ends q).2
  have ne : a ≠ b := fun z => apart _ (trail_ends p).1 (z.symm ▸ (trail_ends q).2)
  apply exclude_five (quotient_undirected hr m) (two_gathers hr g p q apart)
    (fixed_edge hr fx fi xi) (fixed_edge hr fx fy xy)
    (fixed_edge hr fx fa xa) (fixed_edge hr fx fb xb) (fixed_edge hr fi fy iy)
    (fixed_edge hr fi fa ia) (fixed_edge hr fi fb ib)
  · exact ⟨Ne.symm (off _ (sl (trail_ends p).1)).2.2,y,u,yu,fy,left _ lu⟩
  · exact ⟨Ne.symm (off _ (sm (trail_ends q).2)).2.2,y,v,yv,fy,right _ mv⟩
  · exact ⟨ne,c,d,e,left _ (trail_ends p).2,right _ (trail_ends q).1⟩

end Xinghan.Plane
