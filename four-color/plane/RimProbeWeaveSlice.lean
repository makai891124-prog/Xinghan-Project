import RimProbeWeaveGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {A N : Type} {K : Finset A} {L : N → N → Prop}
variable {start finish : A → N → Prop} {P : N → Prop} {i j : A}

/-- Hall's condition from cuts of the underlying walk graph.
    Internal vertices have unlimited capacity. Each letter gets
    exactly one successor and one predecessor. -/
theorem siteTest.cover (h : siteTest L K start finish) :
    siteCover L K start finish := by
  let E : K → Finset ↥K := fun i =>
    Finset.univ.filter (fun j => passage L start finish i.val j.val)
  have d : ∀ Y : Finset ↥K, Y.card ≤ (Y.biUnion E).card := by
    intro Y
    let P := fun b => ∃ i ∈ Y, ∃ a, start i.val a ∧ connect L a b
    have x : obeys L P := by
      rintro _ _ ⟨i,h,a,b,r⟩ e
      exact ⟨i,h,a,b,connect_trans r (connect_of_rel e)⟩
    have b : Y.image Subtype.val ⊆ readyAt K start P := by
      rintro i r
      obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp r
      exact readyAt.mem.mpr ⟨j.property,fun a t => ⟨j,k,a,t,connect_refl _⟩⟩
    have c : reachedAt K finish P ⊆ (Y.biUnion E).image Subtype.val := by
      intro j q
      obtain ⟨w,b,r,i,t,a,g,l⟩ := reachedAt.mem.mp q
      exact Finset.mem_image.mpr ⟨⟨j,w⟩,Finset.mem_biUnion.mpr ⟨i,t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,g,r,l⟩⟩,rfl⟩
    have k := (Finset.card_le_card b).trans ((h P x).trans (Finset.card_le_card c))
    rwa [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective] at k
  obtain ⟨f,k,w⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' E).mp d
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨k,rfl⟩),
    fun i => (Finset.mem_filter.mp (w i)).2⟩
end Frontier

end Xinghan.Plane
