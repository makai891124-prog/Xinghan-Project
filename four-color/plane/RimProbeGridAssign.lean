import RimProbeGridCell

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

lemma gridPick.member (b : t y ∈ J) (k : ∀ i, z i ∈ I ∨ t i ∈ J) (i : S) :
    gridPick z t y I i ∈ I.disjSum J := by
  unfold gridPick
  split
  next h => exact Finset.inl_mem_disjSum.mpr h.2
  next h =>
    apply Finset.inr_mem_disjSum.mpr
    rcases k i with a|a
    · by_cases g : i = y
      · rw [g];exact b
      exact False.elim (h ⟨g,a⟩)
    exact a

theorem assign_pixels {A : Type} [Fintype A] (r : S → A)
    (m : Neighbours R) (s : CoversNames R S)
    (k : ∀ i j : S, R i j → r i ≠ r j) (c : Fintype.card A ≤ 4) :
    CanUse R Quad := by
  rw [←hueSize] at c
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le c
  exact (arcPorts.palette m s).mp ⟨fun i => f (r i),legalPanel.mem.mpr
    ((arcPorts.proper m).mpr (fun i j a b => k i j a (f.injective b)))⟩

theorem gridPick.colour (m : Neighbours R) (s : CoversNames R S)
    (q : soloPaint R z x y) (k : soloPaint R t x y) (b : z x ∈ I) (c : t x ∈ J)
    (d : ∀ i, z i ∈ I ∨ t i ∈ J) (u : I.card + J.card ≤ 4) :
    CanUse R Quad := by
  have a : t y ∈ J := k.equal ▸ c
  let g : S → I.disjSum J := fun i => ⟨_,member a d i⟩
  apply assign_pixels g m s
  · exact fun _ _ h e => proper m q k b h (congrArg Subtype.val e)
  rw [Fintype.card_coe,Finset.card_disjSum]
  exact u

end Frontier

end Xinghan.Plane
