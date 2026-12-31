import RimProbeEvenLocal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

/-- A drawing with one dart for each ordered adjacent pair. -/
structure FlatPrint (R : V → V → Prop) (S : Finset V)
    (G : Hypermap D) (k : D → V) : Prop where
  simple : Neighbours R
  names : CoversNames R S
  draw : Drawing G k R
  tight : Economical G R

def FlatPrint.tag (p : FlatPrint R S G k) (i : D) : S :=
  ⟨k i,label_in_set p.simple p.draw p.tight p.names i⟩

lemma FlatPrint.live (p : FlatPrint R S G k) (i : D) : R (p.tag i) (p.tag (G.edge i)) :=
  all_live p.simple p.draw p.tight i

lemma FlatPrint.face (p : FlatPrint R S G k) (i : D) : p.tag (G.face i) = p.tag i :=
  Subtype.ext (drawing_face p.draw i)

lemma FlatPrint.back (p : FlatPrint R S G k) (i : D) : p.tag (G.edge (G.node i)) = p.tag i :=
  Subtype.ext (return_label p.draw i)

lemma FlatPrint.link (p : FlatPrint R S G k) {a b : S} (h : R a b) :
    ∃ i, p.tag i = a ∧ p.tag (G.edge i) = b := by
  obtain ⟨i,u,v⟩ := p.draw.edge _ _ h
  exact ⟨i,Subtype.ext u,Subtype.ext v⟩

lemma FlatPrint.sum {A : Type} [AddCommMonoid A] (p : FlatPrint R S G k)
    (f : S × S → A) :
    (∑ i, f (p.tag i,p.tag (G.edge i))) = ∑ e ∈ recordDots R S, f e := by
  refine Finset.sum_bij (fun i _ => (p.tag i,p.tag (G.edge i)))
    (fun i _ => recordDots.mem.mpr (p.live i)) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ l
    exact no_parallel p.simple p.draw p.tight (congrArg (fun v => v.1.val) l)
      (congrArg (fun v => v.2.val) l)
  intro e t
  obtain ⟨i,a,b⟩ := p.link (a:=e.1) (b:=e.2) (recordDots.mem.mp t)
  exact ⟨i,Finset.mem_univ _,Prod.ext a b⟩

end Frontier

end Xinghan.Plane
