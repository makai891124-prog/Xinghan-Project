import Bypass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


/-- Replace a by b. The original type of names stays fixed. -/
def fuse (a b x : V) := if x = a then b else x

def quotientAdj (R : V → V → Prop) (f : V → V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ i j, R i j ∧ f i = x ∧ f j = y

lemma fuse_here (a b : V) : fuse a b a = b := by simp [fuse]

lemma fuse_there (a b : V) : fuse a b b = b := by simp [fuse]

lemma to_merged (a b x : V) : fuse a b x = b ↔ x = a ∨ x = b := by
  unfold fuse
  split <;> simp_all

lemma away_merged {a b x : V} (e : ¬(x = a ∨ x = b)) (y : V) :
    fuse a b x = fuse a b y ↔ x = y := by
  constructor
  · intro hy
    by_cases t : y = a
    · rw [t,fuse_here] at hy
      exact False.elim (e ((to_merged a b x).mp hy))
    · simpa only [fuse,ite_eq_right t,ite_eq_right (not_or.mp e).1] using hy
  · exact congrArg _

lemma quotient_undirected (h : Neighbours R) (f : V → V) : Neighbours (quotientAdj R f) := by
  refine ⟨?_,fun _ _ e => e.1⟩
  rintro x y ⟨n,i,j,e,u,v⟩
  exact ⟨n.symm,j,i,h.back i j e,v,u⟩

variable [Fintype D]

theorem merged_faces (h : Drawing G k R) (z : D) (ne : k z ≠ k (G.edge z))
    (i j : WDart z) : fuse (k z) (k (G.edge z)) (k i.val) =
      fuse (k z) (k (G.edge z)) (k j.val) ↔ (G.WalkupF z).cface i j := by
  have hz : ¬G.permF.crossEdge z := fun e => ne ((h.region _ _).mpr e)
  have mem (u : WDart z) : u.val ∈ G.permF.skipEdgeDomain z ↔
      k u.val = k z ∨ k u.val = k (G.edge z) :=
    or_congr (h.region _ _).symm (h.region _ _).symm
  by_cases a : i.val ∈ G.permF.skipEdgeDomain z
  · rw [(to_merged _ _ _).mpr ((mem _).mp a),eq_comm,to_merged,←mem]
    exact (G.permF.cskip_edge_merge z (u:=i) (v:=j) hz a).symm
  · rw [away_merged (mt (mem i).mpr a),h.region]
    exact (G.permF.same_cskip_edge z (u:=i) (v:=j) a).symm

theorem collapse_drawing (h : Drawing G k R) (z : D) (ne : k z ≠ k (G.edge z)) :
    Drawn (quotientAdj R (fuse (k z) (k (G.edge z)))) := by
  let f := fuse (k z) (k (G.edge z))
  refine use_drawing (G:=G.WalkupF z) (k:=fun u => f (k u.val))
    ⟨G.planar_WalkupF z h.planar,flip_skip h.flip z,merged_faces h z ne,?_⟩
  rintro x y ⟨neq,a,b,e,rfl,rfl⟩
  obtain ⟨i,rfl,rfl⟩ := h.edge _ _ e
  have hi : i ≠ z := by
    intro m
    subst i
    exact neq ((fuse_here _ _).trans (fuse_there _ _).symm)
  have hj : G.edge i ≠ z := by
    intro m
    have eq : i = G.edge z := (h.flip i).symm.trans (congrArg G.edge m)
    apply neq
    rw [m,eq,fuse_there,fuse_here]
  refine ⟨⟨i,hi⟩,rfl,?_⟩
  change f (k (skip1 z G.edge i)) = f (k (G.edge i))
  rw [skip1_of_ne z hj]

/-- The operation is valid for every actual edge, with no simplicity,
    degree or connectivity hypothesis on the underlying hypermap. -/
theorem collapse_edge (h : Drawn R) {a b : V} (e : R a b) (ne : a ≠ b) :
    Drawn (quotientAdj R (fuse a b)) := by
  obtain ⟨_,D,ft,G,k,hg,_⟩ := h
  obtain ⟨z,rfl,rfl⟩ := hg.edge _ _ e
  exact collapse_drawing hg z ne

end Xinghan.Plane
