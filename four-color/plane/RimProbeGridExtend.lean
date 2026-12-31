import RimProbeGridCommon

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

theorem gridPick.isolate (m : Neighbours R)
    (q : soloPaint R z x y) (k : soloPaint R t x y) (b : z x ∈ I) (c : t x ∈ J)
    (d : ∀ i, z i ∈ I ∨ t i ∈ J) (u : I.card + J.card ≤ 4) :
    ∃ l, isolatedPair R l x y := by
  have a : t y ∈ J := k.equal ▸ c
  let g : S → I.disjSum J := fun i => ⟨_,member a d i⟩
  have h : Fintype.card ↥(I.disjSum J) ≤ Fintype.card Hue := by
    rw [Fintype.card_coe,Finset.card_disjSum,hueSize]
    exact u
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le h
  refine ⟨fun i => f (g i),q.link,(arcPorts.proper m).mpr ?_,?_,?_⟩
  · exact fun _ _ r e => proper m q k b r (congrArg Subtype.val (f.injective e))
  · exact fun _ r e => left m k b r (congrArg Subtype.val (f.injective e))
  exact fun _ r e => right m q b r (congrArg Subtype.val (f.injective e))

theorem gridMatch.of_no_isolated (m : Neighbours R)
    (q : soloPaint R z x y) (k : soloPaint R t x y)
    (h : ¬∃ l, isolatedPair R l x y) : ∃ σ, gridMatch z t x σ := by
  have g (W : Finset {c : Hue // c ≠ z x}) :
      W.card ≤ (W.biUnion (gridOrbit z t x)).card := by
    by_contra! d
    exact h (gridPick.isolate m q k (gridOrbit.anchor W)
      (Finset.mem_insert_self _ _) (gridOrbit.outside t W) (gridOrbit.small W d))
  obtain ⟨f,a,b⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (gridOrbit z t x)).mp g
  exact gridOrbit.lift f a b

end Frontier

end Xinghan.Plane
