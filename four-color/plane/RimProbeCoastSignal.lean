import RimProbeCoastPairs

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

def driftEdges (R : V → V → Prop) (S : Finset V) (x : V) (f g : V → Hue) :=
  shorePairs R S (recolouredSet S x f g)

theorem driftEdges.translated (z : CriticalNet R S) (t : (v,w) ∈ driftEdges R S x f g)
    (a : ∀ i ∈ recolouredSet S x f g, ¬R x i) :
    omitAt R x v w ∧ (w,v) ∉ driftEdges R S x f g ∧ f v = g v ∧ f w ≠ g w ∧
    Cuts.diff (f v) (f w) ≠ Cuts.diff (g v) (g w) := by
  obtain ⟨⟨l,m⟩,e⟩ := shorePairs.mem.mp t
  have d : v ≠ x := fun s => a w m (s ▸ e)
  have r := (landing.mem.mp l)
  have b := (recolouredSet.outer m (z.simple.back _ _ e) r.1 d r.2.1 z.simple).2.1
  have j := recolouredSet.mem.mp m
  refine ⟨⟨d,j.1,e⟩,shorePairs.unique t,b,j.2.2,?_⟩
  rw [b]
  exact (by decide : ∀ c d e : Hue, d ≠ e → Cuts.diff c d ≠ Cuts.diff c e) _ _ _ j.2.2

lemma FullFan.inside_move [Fintype V] (h : FullFan R x p)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (t : v ∈ recolouredSet S x (B n) (B (n+10))) : ¬R x v := by
  intro e
  obtain ⟨i,rfl⟩ := h.full _ e
  exact (recolouredSet.mem.mp t).2.2 (b.ten_rim i n).1

variable [Fintype V]

theorem FullFan.drift_signal (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (t : (v,w) ∈ driftEdges R S x (B n) (B (n+10))) :
    omitAt R x v w ∧ (w,v) ∉ driftEdges R S x (B n) (B (n+10)) ∧
    B n v = B (n+10) v ∧ B n w ≠ B (n+10) w ∧
    Cuts.diff (B n v) (B n w) ≠ Cuts.diff (B (n+10) v) (B (n+10) w) :=
  driftEdges.translated z.toCriticalNet t (fun _ e => h.inside_move b e)
end Frontier

end Xinghan.Plane
