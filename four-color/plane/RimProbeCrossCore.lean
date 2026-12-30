import RimProbeLoadThirty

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

theorem no_three_core (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (ns : S.Nonempty) (no : NoTriple R) (deg : ∀ a ∈ S, 1 < (friends R S a).card) :
    edgeEnds R S + 8 ≤ 4 * S.card := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest hg
  have hd := total_links h S
  have hn := longer_nodes hr h m hs deg no
  have hf := face_bound hr h m hs
  have he := two_sides (simple_edge hr h m)
  have eu := G.evenGenus
  have q : Fintype.card (Side G) = fcard G.edge Set.univ := count_parts _
  rw [q] at he
  obtain ⟨a,b⟩ := ns
  obtain ⟨v,d⟩ := Finset.card_pos.mp (by have l := deg a b;omega : 0 < (friends R S a).card)
  obtain ⟨x,_,_⟩ := h.edge _ _ (friend_mem.mp d).2
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  have many : 0 < nComp G.glink Set.univ := by
    rw [←count_parts]
    exact Fintype.card_pos_iff.mpr ⟨block G.glink x⟩
  unfold EvenGenus eulerLhs eulerRhs at eu
  rw [show G.genus = 0 from h.planar] at eu
  unfold edgeEnds
  omega

lemma few_edges (z : Neighbours R) (t : S.card = 2) : edgeEnds R S ≤ 2 := by
  have w (i) (e : i ∈ S) : (friends R S i).card ≤ 1 := by
    have g : friends R S i ⊆ S.erase i := fun _ v => Finset.mem_erase.mpr
      ⟨(z.diff _ _ (friend_mem.mp v).2).symm,(friend_mem.mp v).1⟩
    have l := Finset.card_le_card g
    have a := Finset.card_erase_add_one e
    omega
  have g : edgeEnds R S ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum w
  simpa [t] using g

end Frontier

end Xinghan.Plane
