import MixTriangleLaw

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


open Fin.CommRing
variable {f g l r : D → Bit}


lemma delta_rev (m : Integral (net h) u) (n : Integral (net h) v) (x : D) :
    delta u v (G.edge x) = delta u v x := by
  have a : u (G.edge x) = u x := m.symm _
  have b : v (G.edge x) = v x := n.symm _
  simp only [delta,bval,a,b]

lemma narrow_bit (m : Narrow h p u a) (i : I) : bval u (p i) = here a i := by
  by_cases e : i = a
  · simp [e,bval,here,m.at_a]
  simp [bval,here,e,m.rest _ e]

theorem trace_exists (hp : G.Planar) (m : ∀ i, ∃ v, Narrow h p v i)
    (a b : I) : ∃ f, TracePair G p f a b := by
  obtain ⟨u,q⟩ := m a
  obtain ⟨v,t⟩ := m b
  obtain ⟨f,k,g⟩ := integrate_bits h hp (delta_rev q.legal.1 t.legal.1)
    (delta_turn q.legal.1 t.legal.1)
  refine ⟨f,k,?_⟩
  intro i
  rw [g,delta,narrow_bit q,narrow_bit t,pairBit]

lemma even_patch (m : EvenAt G l) (n : EvenAt G r) (W : Set (Site G)) :
    EvenAt G (fun x => if site G x ∈ W then l x else r x) := by
  intro x
  by_cases q : site G x ∈ W
  · simp only [same_site,q,ite_true,m x]
  simp only [same_site,q,ite_false,n x]

lemma delta_regular (m : regular h u) (n : regular h v) :
    EvenAt G (delta u v) := by
  intro x
  obtain ⟨u',k,j⟩ := m (site G x)
  obtain ⟨v',p,q⟩ := n (site G x)
  have e (y) (a : site G y = site G x) : delta u v y = delta u' v' y := by
    simp only [delta,bval,j y a,q y a]
  rw [e _ rfl,e _ (same_site G x),e _ ((same_site G _).trans (same_site G x))]
  exact delta_turn k p x

end Marginal

end Xinghan.Plane
