import Locked

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


/-- The combinatorial graph need only be a subgraph of the dual map.
    Unused faces, extra edges, fixed darts and omitted isolated vertices
    are allowed. Different face orbits have different names. -/
structure Drawing [Fintype D] (G : Hypermap D) (k : D → V) (R : V → V → Prop) : Prop where
  planar : G.Planar
  flip : ∀ i, G.edge (G.edge i) = i
  region : ∀ i j, k i = k j ↔ G.cface i j
  edge : ∀ a b, R a b → ∃ i, k i = a ∧ k (G.edge i) = b

def RealizedAt (R : V → V → Prop) (n : ℕ) : Prop :=
  ∃ (D : Type) (_ft : Fintype D) (G : Hypermap D) (k : D → V),
    Drawing G k R ∧ Fintype.card D = n

def Drawn (R : V → V → Prop) : Prop := ∃ n, RealizedAt R n

structure Neighbours (R : V → V → Prop) : Prop where
  back : ∀ a b, R a b → R b a
  diff : ∀ a b, R a b → a ≠ b

lemma use_drawing [Fintype D] (h : Drawing G k R) : Drawn R :=
  ⟨_,D,‹Fintype D›,G,k,h,rfl⟩

theorem fewer_edges (hr : Drawn R) {S : V → V → Prop} (hs : ∀ a b, S a b → R a b) :
    Drawn S := by
  obtain ⟨_,D,ft,G,k,h,_⟩ := hr
  exact use_drawing (G:=G) (k:=k)
    ⟨h.planar,h.flip,h.region,fun a b e => h.edge _ _ (hs a b e)⟩

lemma flip_skip [Finite D] [DecidableEq D] (he : ∀ i, G.edge (G.edge i) = i) (z : D)
    (x : WDart z) : skip z G.edgeI (skip z G.edgeI x) = x := by
  apply Subtype.ext
  rw [skip_val,skip_val]
  by_cases h : G.edge x.val = z
  · rw [skip1_of_eq z h]
    have e : G.edge z = x.val := (congrArg G.edge h.symm).trans (he _)
    rw [e,skip1_of_eq z h,e]
  · rw [skip1_of_ne z h,skip1_of_ne z (show G.edge (G.edge x.val) ≠ z by rw [he];exact x.property),he]

variable [Fintype D]

lemma drawing_face (h : Drawing G k R) (x : D) : k (G.face x) = k x :=
  (h.region _ _).mpr (G.cfaceC.mp (fconnect1 _ _))

def Economical (_G : Hypermap D) (R : V → V → Prop) : Prop :=
  ∀ n, RealizedAt R n → Fintype.card D ≤ n

theorem cheapest (hr : Drawn R) :
    ∃ (D : Type) (_ft : Fintype D) (G : Hypermap D) (k : D → V),
      Drawing G k R ∧ Economical G R := by
  let h : ∃ n, RealizedAt R n := hr
  obtain ⟨D,ft,G,k,hk,n⟩ := Nat.find_spec h
  refine ⟨D,ft,G,k,hk,?_⟩
  intro m e
  rw [n]
  exact Nat.find_min' h e

end Xinghan.Plane
