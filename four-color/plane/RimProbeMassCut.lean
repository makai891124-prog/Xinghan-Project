import RimProbeMassDart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R : V → V → Prop}
variable {S : Finset V} {P : V → Bool}


lemma cuts.per_edge (P : V → Bool) (a b : V) :
    cuts P a b = bitMass (P a) + bitMass (P b) - 2 * together P a b := by
  unfold cuts together
  cases P a <;> cases P b <;> rfl

lemma faceCut.two (d : faceCut R P) {a b c : V}
    (i : R a b) (j : R b c) (l : R c a) :
    faceLine (cuts P) a b c = 2 := by
  have u := d _ _ _ i j l
  unfold faceLine cuts
  revert u
  generalize P a = f, P b = g, P c = h
  revert f g h
  decide

variable [Fintype D]

theorem MaximalNet.cut_count (z : MaximalNet R S) (h : Drawing G k R) (m : Economical G R)
    (d : faceCut R P) :
    3 * (∑ i, cuts P (k i) (k (G.node i))) = 2 * (Fintype.card D : ℤ) := by
  let L := fun i => cuts P (k i) (k (G.node i))
  have v (i : D) : L i + L (G.node i) + L (G.node (G.node i)) = 2 := by
    have a := all_live z.simple h m (G.node i)
    rw [return_label h] at a
    have b := z.corner h m i
    have c := all_live z.simple h m i
    unfold L
    rw [z.node_three h m,z.node_back h m]
    exact d.two (z.simple.back _ _ a) (z.simple.back _ _ b) (z.simple.back _ _ c)
  have e : (∑ i, (L i + L (G.node i) + L (G.node (G.node i)))) = ∑ _ : D, (2:ℤ) :=
    Finset.sum_congr rfl (fun i _ => v i)
  have u := node_sum G (fun i => L (G.node i))
  simp only [Finset.sum_add_distrib,u,node_sum G L,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at e
  change 3 * (∑ i, L i) = _
  omega

variable [Fintype V]

theorem MaximalNet.even_mass (z : MaximalNet R S) (d : faceCut R P) :
    2 ∣ vertexMass R S P := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  have w := z.cut_count h m d
  have u := both_even z.toCriticalNet h m P
  have v := darts_even z.toCriticalNet h m
  have r := node_sum G (fun i => bitMass (P (k i)))
  rw [vertexMass.count z.toCriticalNet h m]
  simp only [cuts.per_edge,Finset.sum_sub_distrib,Finset.sum_add_distrib,r,
    ← Finset.mul_sum] at w
  omega
end Frontier

end Xinghan.Plane
