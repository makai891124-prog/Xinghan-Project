import RimProbeDartThird

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

variable {W : V → V → ℤ} {o : V} {p : Fin 5 → V}

def faceLine (W : V → V → ℤ) (a b c : V) := W a b + W b c + W c a

lemma line_cycle (W : V → V → ℤ) (a b c : V) :
    faceLine W a b c = faceLine W b c a := by unfold faceLine;omega

variable [Fintype D]

lemma node_sum (G : Hypermap D) (F : D → ℤ) :
    ∑ i, F (G.node i) = ∑ i, F i := by
  apply Fintype.sum_bijective G.node
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.nodeI,rfl⟩)
  intro i
  rfl

lemma count_line (h : Drawing G k R) (w : ∀ a b, W a b = - W b a) :
    ∑ i, W (k i) (k (G.node i)) = 0 := by
  have m : (∑ i, W (k i) (k (G.node i))) = ∑ i, W (k (G.edge i)) (k i) := by
    apply Fintype.sum_bijective G.node
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.nodeI,rfl⟩)
    intro i
    rw [return_label h]
  have t : (∑ i, W (k (G.edge i)) (k i)) = ∑ i, - W (k (G.edge i)) (k i) := by
    apply Fintype.sum_bijective G.edge
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩)
    intro i
    rw [h.flip]
    exact w _ _
  rw [Finset.sum_neg_distrib] at t
  omega

theorem MaximalNet.cancel_faces (z : MaximalNet R S) (h : Drawing G k R) (m : Economical G R)
    (w : ∀ a b, W a b = - W b a) :
    ∑ i, faceLine W (k i) (k (G.node i)) (k (G.edge i)) = 0 := by
  let L := fun i => W (k i) (k (G.node i))
  have v (i) : faceLine W (k i) (k (G.node i)) (k (G.edge i)) =
      L i + L (G.node i) + L (G.node (G.node i)) := by
    unfold faceLine L
    rw [z.node_three h m,z.node_back h m]
  have g : ∑ i, L i = 0 := count_line h w
  have b := node_sum G (fun i => L (G.node i))
  simp only [v,Finset.sum_add_distrib,b,node_sum G L,g,add_zero]

end Frontier

end Xinghan.Plane
