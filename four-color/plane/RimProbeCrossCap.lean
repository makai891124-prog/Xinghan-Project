import RimProbeCrossStrip

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

theorem FullFan.cross_bound (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = lockB) :
    edgeEnds (crossOnly R (firstMap f)) (S.erase x) + 10 ≤ 4 * (S.erase x).card := by
  let E := crossOnly R (placeTrue x f)
  have w : CoversNames E S := fun _ _ v => z.names _ _ v.1
  have v : x ∈ S := (z.names _ _ (h.spoke 0)).1
  have a : 3 ≤ S.card := by
    have u : friends R S x ⊆ S := fun _ m => (friend_mem.mp m).1
    have c := Finset.card_le_card u
    rw [h.card z] at c
    omega
  have l : Neighbours E := cross_simple z.simple _
  have b := no_three_planar l (fewer_edges z.drawn (fun _ _ e => e.1)) w a (cross_no_three _ _)
  have d := edgeEnds_insert (S:=S.erase x) l (Finset.notMem_erase x S)
  rw [Finset.insert_erase v] at d
  have m := Finset.card_erase_add_one v
  have r : 3 ≤ (friends E (S.erase x) x).card := h.cross_three z t
  have e : edgeEnds E (S.erase x) = edgeEnds (crossOnly R (firstMap f)) (S.erase x) := by
    apply Finset.sum_congr rfl
    intro i k
    apply congrArg Finset.card
    ext j
    simp only [friend_mem,E,crossOnly,placeTrue,firstMap,ite_eq_right (Finset.mem_erase.mp k).1]
    by_cases c : j = x
    · simp [c]
    rw [ite_eq_right c]
  omega

end Frontier

end Xinghan.Plane
