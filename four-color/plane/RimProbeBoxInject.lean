import RimProbeBoxGraph

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

lemma bandEdge.inj (t : gateApart p) {i l : I} {a d : BandPort}
    (h : bandEdge p i a = bandEdge p l d) : (i,a) = (l,d) := by
  rcases a with ⟨j,k⟩
  rcases d with ⟨s,r⟩
  have h₁ : i = l ∧ j = s := by simpa [bandEdge] using congrArg Prod.fst h
  obtain ⟨rfl,rfl⟩ := h₁
  have e := setBranch.inj i (show setBranch i (branchTip (p i) j k) =
    setBranch i (branchTip (p i) j r) from congrArg Prod.snd h)
  rw [branchTip.inj j (t i j) e]

lemma liftEdge.inj (t : gateApart p) (E : Finset (V × V)) :
    Injective (liftEdge p E) := by
  rintro (a|⟨i,a⟩) (d|⟨l,d⟩) h
  · apply congrArg Sum.inl
    apply Subtype.ext
    exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  · simp [liftEdge,bandEdge] at h
  · simp [liftEdge,bandEdge] at h
  exact congrArg Sum.inr (bandEdge.inj t h)

variable [Fintype I]

lemma bandGraph.card (t : gateApart p) (E : Finset (V × V)) :
    (bandGraph E p).card = E.card + Fintype.card I * 20 := by
  rw [bandGraph,Finset.card_image_of_injective _ (liftEdge.inj t E)]
  simp [Fintype.card_sum,Fintype.card_prod,BandPort]

lemma Patched.card [Fintype V] :
    Fintype.card (Patched V I) = Fintype.card V + Fintype.card I * 6 := by
  simp [Patched,InSpot,Fintype.card_sum,Fintype.card_prod]
end Frontier

end Xinghan.Plane
