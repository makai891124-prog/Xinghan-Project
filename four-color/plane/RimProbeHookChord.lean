import RimProbeSixRoutes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R L : V → V → Prop}
variable {x a b c v w : V} {S : Finset V}

def unhook (R : V → V → Prop) (x a v w : V) :=
  R v w ∧ ¬(v = x ∧ w = a) ∧ ¬(v = a ∧ w = x)

lemma unhook_back (hr : Neighbours R) (x a : V) : Neighbours (unhook R x a) := by
  refine ⟨fun i j e => ⟨hr.back _ _ e.1,?_,?_⟩,fun _ _ e => hr.diff _ _ e.1⟩
  · exact fun q => e.2.2 q.symm
  exact fun q => e.2.1 q.symm

variable [Fintype D]

theorem unhook_dart (h : Drawing G k R) (i : D) :
    Drawing (G.WalkupN i) (fun j => k j.val) (unhook R (k i) (k (G.edge i))) := by
  have b : Drawing G k (unhook R (k i) (k (G.edge i))) :=
    ⟨h.planar,h.flip,h.region,fun _ _ e => h.edge _ _ e.1⟩
  apply bypass b
  rintro v w ⟨e,t,d⟩
  obtain ⟨j,rfl,rfl⟩ := h.edge _ _ e
  refine ⟨j,rfl,rfl,fun q => t ⟨congrArg k q,congrArg (k ∘ G.edge) q⟩,?_⟩
  intro q
  exact d ⟨congrArg k ((h.flip j).symm.trans (congrArg G.edge q)),congrArg k q⟩

lemma insert_between (h : Drawing G k R) (j : D)
    (t : k (G.edge (G.face j)) ≠ k (G.edge j)) :
    Drawn (withEdge R (k (G.edge (G.face j))) (k (G.edge j))) := by
  have e := G.edgeK (G.edge j)
  rw [h.flip] at e
  have n : G.node (G.node (G.face j)) ≠ G.face j := by
    intro b
    have q := return_label h (G.node (G.face j))
    rw [b,e] at q
    exact t q
  have b := add_corner h n
  rwa [e] at b

/-- Delete a dart at the centre and insert the chord across its old position.
    Its two flanking darts survive the deletion. -/
theorem hook_chord (h : Drawing G k R) (i j : D)
    (l : G.face j = i) (a : j ≠ i) (b : G.face i ≠ i)
    (p : G.edge j ≠ i) (q : G.edge (G.face i) ≠ i)
    (d : k (G.edge (G.face i)) ≠ k (G.edge j)) :
    Drawn (withEdge (unhook R (k i) (k (G.edge i)))
      (k (G.edge (G.face i))) (k (G.edge j))) := by
  let y : WDart i := ⟨j,a⟩
  have f : (G.WalkupN i).face y = (⟨G.face i,b⟩ : WDart i) := by
    apply Subtype.ext
    exact skip1_of_eq i l
  let g : WDart i → V := fun j => k j.val
  have v : g ((G.WalkupN i).edge y) = k (G.edge j) :=
    congrArg k (skip1_of_ne i p)
  have t : g ((G.WalkupN i).edge ((G.WalkupN i).face y)) = k (G.edge (G.face i)) := by
    rw [f]
    exact congrArg k (skip1_of_ne i q)
  rw [← t,← v]
  exact insert_between (unhook_dart h i) y (fun a => d (t.symm.trans (a.trans v)))

end Frontier

end Xinghan.Plane
