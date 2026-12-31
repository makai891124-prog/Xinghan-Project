import RimProbeWeaveSlice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {A N : Type} {K : Finset A} {L : N → N → Prop}
variable {start finish : A → N → Prop} {P : N → Prop} {i j : A}

theorem siteCover.test (h : siteCover L K start finish) : siteTest L K start finish := by
  obtain ⟨f,k⟩ := h
  intro P r
  let g := fun i : readyAt K start P => f ⟨i.val,(readyAt.mem.mp i.property).1⟩
  have u : Injective g := by
    intro i j a
    exact Subtype.ext (congrArg (fun k : K => k.val) (f.injective a))
  have s : (Finset.univ.image g).image Subtype.val ⊆ reachedAt K finish P := by
    intro j d
    obtain ⟨l,w,rfl⟩ := Finset.mem_image.mp d
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp w
    obtain ⟨e,c⟩ := readyAt.mem.mp i.property
    obtain ⟨a,b,v,t,w⟩ := k ⟨i.val,e⟩
    exact reachedAt.mem.mpr ⟨(g i).property,b,t,r.walk (c a v) w⟩
  have b := Finset.card_le_card s
  rwa [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ u,Finset.card_univ,Fintype.card_coe] at b

theorem siteCover.iff : siteCover L K start finish ↔ siteTest L K start finish :=
  ⟨test,siteTest.cover⟩
end Frontier

end Xinghan.Plane
