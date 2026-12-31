import RimProbeEvenBundles

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

theorem nodeBundle.exactly (p : FlatPrint R S G k)
    (g : ∀ a ∈ S, 1 < (friends R S a).card)
    (a : Fintype.card D = 3 * fcard G.node Set.univ) :
    ∀ b : Site G, (nodeBundle G b).card = 3 := by
  have v (b : Site G) : 3 ≤ (nodeBundle G b).card := by
    obtain ⟨i,rfl⟩ := block_surj (frel G.node) b
    obtain ⟨q,r⟩ := nodeBundle.three p g i
    exact q.ge.trans (Finset.card_le_card r)
  have h : (∑ b : Site G, (nodeBundle G b).card) = Fintype.card D := by
    unfold nodeBundle
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have f : (∑ _b : Site G, (3:ℕ)) = Fintype.card D := by
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm,a]
    exact congrArg (3 * ·) (count_parts _)
  intro b
  by_contra t
  have k := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => v i)
    ⟨b,Finset.mem_univ _,lt_of_le_of_ne (v b) (Ne.symm t)⟩
  exact (ne_of_lt k) (f.trans h.symm)

end Frontier

end Xinghan.Plane
