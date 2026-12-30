import RimProbeDartFaces

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

variable {W : V → V → ℤ} {o : V} {p : Fin 5 → V}

def atHole (W : V → V → ℤ) (o : V) (a b c : V) : ℤ :=
  if a = o then faceLine W a b c else 0

variable [Fintype D]

theorem MaximalNet.cancel_outside (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) (w : ∀ a b, W a b = - W b a)
    (t : ∀ a b c, omitAt R o a b → omitAt R o b c → omitAt R o c a →
      faceLine W a b c = 0) :
    ∑ i, atHole W o (k i) (k (G.node i)) (k (G.edge i)) = 0 := by
  let L := fun i => atHole W o (k i) (k (G.node i)) (k (G.edge i))
  have e (i) : faceLine W (k i) (k (G.node i)) (k (G.edge i)) =
      L i + L (G.node i) + L (G.node (G.node i)) := by
    have a := all_live z.simple h m (G.node i)
    have b := z.corner h m i
    have c := all_live z.simple h m i
    rw [return_label h] at a
    have l := z.simple.diff _ _ a
    have r := z.simple.diff _ _ b
    have y := z.simple.diff _ _ c
    unfold L
    rw [z.node_three h m,return_label h (G.node i),return_label h i,z.node_back h m]
    by_cases u : k i = o
    · subst o
      simp [atHole,l,y.symm]
    by_cases v : k (G.node i) = o
    · subst o
      simp only [atHole,ite_eq_right u,ite_eq_right r,ite_true,add_zero,zero_add]
      exact line_cycle _ _ _ _
    by_cases p : k (G.edge i) = o
    · subst o
      simp only [atHole,ite_eq_right u,ite_eq_right v,ite_true,add_zero,zero_add]
      exact (line_cycle _ _ _ _).symm
    simp only [atHole,ite_eq_right u,ite_eq_right v,ite_eq_right p,zero_add]
    exact t _ _ _ ⟨u,v,z.simple.back _ _ a⟩ ⟨v,p,z.simple.back _ _ b⟩ ⟨p,u,z.simple.back _ _ c⟩
  have v := z.cancel_faces h m w
  have u := node_sum G (fun i => L (G.node i))
  simp only [e,Finset.sum_add_distrib,u,node_sum G L] at v
  change ∑ i, L i = 0
  omega

end Frontier

end Xinghan.Plane
