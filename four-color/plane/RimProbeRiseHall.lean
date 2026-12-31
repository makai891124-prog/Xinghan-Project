import RimProbeRiseOrder
import Mathlib.Combinatorics.Hall.Finite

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

/-- A directed form of the finite marriage criterion. A reachable
    endpoint is reserved for each start. Paths may overlap. -/
theorem reserve_by_closure {A : Type} (L : A → A → Prop)
    (B C : Finset A)
    (h : ∀ P : A → Prop, (∀ i j, P i → L i j → P j) →
      (B.filter P).card ≤ (C.filter P).card) :
    ∃ f : B → A, Injective f ∧ ∀ i, f i ∈ C ∧ connect L i.val (f i) := by
  let D : B → Finset A := fun i => C.filter (connect L i.val)
  have r : ∀ Y : Finset B, Y.card ≤ (Y.biUnion D).card := by
    intro Y
    let P : A → Prop := fun a => ∃ i ∈ Y, connect L i.val a
    let _ : DecidablePred P := fun i => Classical.propDecidable (P i)
    have b : Y.image (fun t : B => t.val) ⊆ B.filter P := by
      intro a q
      obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp q
      exact Finset.mem_filter.mpr ⟨i.property,i,k,connect_refl _⟩
    have c : C.filter P ⊆ Y.biUnion D := by
      intro a q
      obtain ⟨w,i,k,d⟩ := Finset.mem_filter.mp q
      exact Finset.mem_biUnion.mpr ⟨i,k,Finset.mem_filter.mpr ⟨w,d⟩⟩
    have u := Finset.card_le_card b
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at u
    refine u.trans ((h P ?_).trans (Finset.card_le_card c))
    rintro i j ⟨w,t,q⟩ e
    exact ⟨w,t,connect_trans q (connect_of_rel e)⟩
  obtain ⟨f,k,w⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' D).mp r
  exact ⟨f,k,fun i => Finset.mem_filter.mp (w i)⟩

end Frontier

end Xinghan.Plane
