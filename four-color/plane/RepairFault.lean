import LiftRoute

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

def patchEdge (R : V → V → Prop) (x i : V) (f : V → Hue) :=
  resetAt (change R x f black blue i) x black

/-- Swapping black and blue on the i-side and keeping x black repairs
    the unique faulty edge. Only separation at that edge is used. -/
theorem repair_fault (z : AroundEdge R S x i) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (edges : Remnant R K E) (p : OnePair R x i K)
    (m : staged K b f) (t : unlike E f) (h : colourRoute E a b red f) :
    ProperOn R (patchEdge R x i f) := by
  have r := (records_iff (A:=asGraph z.simple) p edges m).mp t
  have g := changed_good r.1 black blue i
  have away (j : V) (e : R x j) : change R x f black blue i j ≠ black := by
    intro l
    rw [change] at l
    split at l
    next q => exact incompatible_paths z k ne edges m p h e (swap_hit _ _ _ l) q
    next q =>
      have w := r.2 j e (l.trans ((m.2 i).mpr p.right).symm)
      exact q (w.symm ▸ (show tied R x f black blue i i from connect_refl _))
  intro j l t
  have d := z.simple.diff _ _ t
  by_cases u : j = x
  · subst j
    rw [patchEdge,resetAt,resetAt,ite_eq_left rfl,ite_eq_right d.symm]
    exact (away _ t).symm
  by_cases v : l = x
  · subst l
    rw [patchEdge,resetAt,resetAt,ite_eq_right u,ite_eq_left rfl]
    exact away _ (z.simple.back _ _ t)
  rw [patchEdge,resetAt,resetAt,ite_eq_right u,ite_eq_right v]
  exact g j l ⟨t,u,v⟩

theorem repair_from_span [Fintype V] (z : AroundEdge R S x i)
    (k : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) (p : OnePair R x i K)
    (edges : Remnant R K E) (signal : spanSum K b E ≠ 0) :
    ∃ f ∈ properBatch K b E, colourRoute E a b red f ∧ ProperOn R (patchEdge R x i f) := by
  have ha := neighbour_clear p k.xa (z.simple.diff _ _ k.ia)
  have hb := neighbour_clear p k.xb (z.simple.diff _ _ k.ib)
  obtain ⟨f,hf,t⟩ := link_from_sum ha hb edges.outside
    (v:=red) (by decide) (by decide) signal
  obtain ⟨m,g⟩ := batch_mem.mp hf
  exact ⟨f,hf,t,repair_fault z k ne edges p m (edge_list_iff.mpr g) t⟩

theorem colour_from_span [Fintype V] (z : AroundEdge R S x i)
    (k : Shared (asGraph z.simple) x i a b) (ne : a ≠ b) (p : OnePair R x i K)
    (edges : Remnant R K E) (signal : spanSum K b E ≠ 0) : Boundary.Colorable R := by
  obtain ⟨f,_,_,g⟩ := repair_from_span z k ne p edges signal
  exact ⟨patchEdge R x i f,g⟩

end Xinghan.Plane
