import RimProbeDartHole

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

variable {W : V → V → ℤ} {o : V} {p : Fin 5 → V}

lemma five_mod_four (U : Finset D) (b : U.card = 5) (w : D → ℤ)
    (m : ∀ i ∈ U, w i = 2 ∨ w i = -2) : (∑ i ∈ U, w i) ≠ 0 := by
  have a : 4 ∣ ∑ i ∈ U, (w i - 2) := by
    apply Finset.dvd_sum
    intro i k
    rcases m _ k with v|v <;> rw [v] <;> decide
  rw [Finset.sum_sub_distrib,Finset.sum_const,b] at a
  norm_num at a
  omega

variable [Fintype D]

lemma label_count (z : CriticalNet R S) (h : Drawing G k R) (m : Economical G R)
    (o : V) : (Finset.univ.filter fun i => k i = o).card = (friends R S o).card := by
  let A := Finset.univ.filter (fun i => k i = o)
  have e : A.image (fun i => k (G.edge i)) = friends R S o := by
    ext v
    rw [Finset.mem_image,friend_mem]
    constructor
    · rintro ⟨i,a,rfl⟩
      have b := all_live z.simple h m i
      rw [(Finset.mem_filter.mp a).2] at b
      exact ⟨(z.names _ _ b).2,b⟩
    rintro ⟨_,d⟩
    obtain ⟨i,t,u⟩ := h.edge _ _ d
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩,u⟩
  rw [← e,Finset.card_image_iff.mpr]
  intro i u j v y
  exact no_parallel z.simple h m
    ((Finset.mem_filter.mp u).2.trans (Finset.mem_filter.mp v).2.symm) y

end Frontier

end Xinghan.Plane
