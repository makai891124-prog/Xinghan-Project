import RimProbeTwinAll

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

def edgeEnds (R : V → V → Prop) (S : Finset V) := ∑ v ∈ S, (friends R S v).card

theorem edgeEnds_insert (z : Neighbours R) (h : x ∉ S) :
    edgeEnds R (insert x S) = edgeEnds R S + 2 * (friends R S x).card := by
  have y : friends R (insert x S) x = friends R S x := by
    ext j
    simp only [friend_mem,Finset.mem_insert]
    refine ⟨fun a => ⟨?_,a.2⟩,fun a => ⟨.inr a.1,a.2⟩⟩
    exact a.1.resolve_left (z.diff _ _ a.2).symm
  unfold edgeEnds
  rw [Finset.sum_insert h,y,across_count z S (insert x S),Finset.sum_insert h]
  omega

theorem FullFan.edge_cap (h : FullFan R x p) (z : CriticalNet R S) :
    edgeEnds R (S.erase x) + 16 ≤ 6 * (S.erase x).card := by
  have u := charge_budget z
  have v : x ∈ S := (z.names _ _ (h.spoke 0)).1
  have e : friends R (S.erase x) x = friends R S x := by
    ext a
    simp only [friend_mem,Finset.mem_erase]
    exact ⟨fun m => ⟨m.1.2,m.2⟩,fun m => ⟨⟨(z.simple.diff _ _ m.2).symm,m.1⟩,m.2⟩⟩
  have b := edgeEnds_insert (S:=S.erase x) z.simple (Finset.notMem_erase x S)
  rw [Finset.insert_erase v,e,h.card z] at b
  have l := Finset.card_erase_add_one v
  unfold edgeEnds at *
  omega

end Frontier

end Xinghan.Plane
