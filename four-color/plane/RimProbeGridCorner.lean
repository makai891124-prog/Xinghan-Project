import RimProbeGridSpare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

theorem closestSolo.three_swaps (p : closestSolo R z t x y x y) (a : z x ≠ t x) :
    3 * (edits z t).card ≤ S.card + 2 * (huePile z (z x)).card := by
  let T := (Finset.univ : Finset Hue).erase (z x)
  have g : T.card = 3 := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,hueSize]
  have d : ∀ r ∈ T, (edits z t).card ≤ (huePile z (z x)).card + (huePile z r).card :=
    fun r q => p.swap_bound a (Finset.mem_erase.mp q).1
  have k := Finset.sum_le_sum d
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,g,nsmul_eq_mul,
    nsmul_eq_mul] at k
  have b : (∑ r ∈ T, (huePile z r).card) + (huePile z (z x)).card = S.card :=
    (Finset.sum_erase_add _ (fun r => (huePile z r).card) (Finset.mem_univ _)).trans
      (huePile.partition z)
  omega

end Frontier

end Xinghan.Plane
