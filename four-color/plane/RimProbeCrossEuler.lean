import RimProbeCrossCore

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

theorem no_three_planar {S : Finset V} {R : V → V → Prop}
    (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (ns : 3 ≤ S.card) (no : NoTriple R) :
    edgeEnds R S + 8 ≤ 4 * S.card := by
  by_cases deg : ∀ a ∈ S, 1 < (friends R S a).card
  · exact no_three_core hr hg hs (Finset.card_pos.mp (by omega)) no deg
  push Not at deg
  obtain ⟨x,e,t⟩ := deg
  have c := Finset.card_erase_add_one e
  have b := edgeEnds_insert (S:=S.erase x) hr (Finset.notMem_erase x S)
  rw [Finset.insert_erase e] at b
  have a := Finset.card_le_card (friends_subset R (Finset.erase_subset x S) x)
  by_cases d : (S.erase x).card = 2
  · have y := few_edges hr d
    omega
  have r : Neighbours (omitAt R x) :=
    ⟨fun i j a => ⟨a.2.1,a.1,hr.back _ _ a.2.2⟩,fun i j a => hr.diff _ _ a.2.2⟩
  have w : CoversNames (omitAt R x) (S.erase x) :=
    fun i j p => ⟨Finset.mem_erase.mpr ⟨p.1,(hs _ _ p.2.2).1⟩,
      Finset.mem_erase.mpr ⟨p.2.1,(hs _ _ p.2.2).2⟩⟩
  have y := no_three_planar r (fewer_edges hg fun _ _ l => l.2.2) w (by omega)
    (fun i j k l m n => no i j k l.2.2 m.2.2 n.2.2)
  have q : edgeEnds (omitAt R x) (S.erase x) = edgeEnds R (S.erase x) := by
    apply Finset.sum_congr rfl
    intro i v
    apply congrArg Finset.card
    ext j
    rw [friend_mem,friend_mem]
    exact ⟨fun p => ⟨p.1,p.2.2.2⟩,fun p =>
      ⟨p.1,(Finset.mem_erase.mp v).1,(Finset.mem_erase.mp p.1).1,p.2⟩⟩
  omega
termination_by S.card
decreasing_by omega

end Frontier

end Xinghan.Plane
