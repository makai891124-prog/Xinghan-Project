import Defects

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D} {z : D → Digit}


/-- No face condition is imposed here. -/
structure Arrows (G : Hypermap D) (z : D → Digit) : Prop where
  live : ∀ x, z x ≠ 0
  same : ∀ x, z (G.node x) = z x

abbrev threefold (G : Hypermap D) (z : D → Digit) := (turn G z).cover

theorem components_branch (hc : G.Connected) (hx : ∃ x, charge G.face z x ≠ 0) :
    (threefold G z).Connected := by
  obtain ⟨x,hx⟩ := hx
  exact together G.glinkC (threefold G z).glinkC (turn G z).liftStep hc x
    (fun a b => (threefold G z).gcomp_of_cface (full_branch G.faceI z x hx a b))

theorem arrows_count (hu : G.Cubic) (a : Arrows G z) :
    (threefold G z).eulerRhs + 2 * defects G.face z = 3 * G.eulerRhs := by
  have he : fcard (threefold G z).edge Set.univ = fcard G.edge Set.univ * 3 := by
    rw [← show Fintype.card Digit = 3 from Fintype.card_fin 3]
    exact
      count_flat G.edgeI (threefold G z).edgeI (stay _)
  have hn : fcard (threefold G z).node Set.univ = fcard G.node Set.univ * 3 := by
    have h : Returns G.node (turn G z).n := by
      apply return_three (fun x => G.cubicP.mp hu x (Set.mem_univ x))
      intro x t
      change t + z x + z (G.node x) + z (G.node (G.node x)) = t
      rw [a.same,a.same,a.same,triple_update]
    rw [← show Fintype.card Digit = 3 from Fintype.card_fin 3]
    exact count_flat G.nodeI (threefold G z).nodeI h
  have hf : fcard (threefold G z).face Set.univ + 2 * defects G.face z =
      3 * fcard G.face Set.univ := branch_count G.faceI z (threefold G z).faceI
  unfold eulerRhs
  omega

/-- The Riemann-Hurwitz identity for this finite three-sheeted construction.
    No assumption of planarity, connectedness or flatness. -/
theorem branched_euler (hu : G.Cubic) (a : Arrows G z) :
    (threefold G z).genus + 3 * nComp G.glink Set.univ =
      3 * G.genus + nComp (threefold G z).glink Set.univ + defects G.face z := by
  have ho := arrows_count hu a
  have h := G.evenGenus
  have ht := (threefold G z).evenGenus
  unfold EvenGenus eulerLhs at h ht
  rw [Fintype.card_prod,show Fintype.card Digit = 3 from Fintype.card_fin 3] at ht
  omega

theorem branch_formula (hp : G.Planar) (hc : G.Connected) (hu : G.Cubic)
    (a : Arrows G z) (hx : ∃ x, charge G.face z x ≠ 0) :
    defects G.face z = (threefold G z).genus + 2 := by
  have ht := components_branch hc hx
  have hb := branched_euler hu a
  unfold Planar at hp
  unfold Connected at hc ht
  omega

theorem defects_iff (f : D → D) (hi : Injective f) (z : D → Digit) :
    defects f z = 0 ↔ ∀ x, charge f z x = 0 := by
  rw [defects,Fintype.card_eq_zero_iff]
  constructor
  · intro h x
    by_contra h'
    exact h.false ⟨_,(defect_at hi z x).mpr h'⟩
  · intro h
    refine ⟨?_⟩
    rintro ⟨q,hq⟩
    exact hq (h _)

theorem repair_one (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (a : Arrows G z) (small : defects G.face z ≤ 1) : G.FourColorable := by
  apply (signs_iff hp h).mp
  refine ⟨z,a.live,a.same,?_⟩
  by_cases hx : ∃ x, charge G.face z x ≠ 0
  · have he := branch_formula hp hc h.cubic a hx
    omega
  · exact fun x => not_not.mp (fun ne => hx ⟨x,ne⟩)

theorem plane_two (hp : G.Planar) (hc : G.Connected) (hu : G.Cubic)
    (a : Arrows G z) (small : defects G.face z = 2) :
    (threefold G z).Connected ∧ (threefold G z).Planar := by
  have hx : ∃ x, charge G.face z x ≠ 0 := by
    by_contra hn
    have hz := (defects_iff G.face G.faceI z).mpr
      (fun x => not_not.mp (fun ne => hn ⟨x,ne⟩))
    omega
  refine ⟨components_branch hc hx,?_⟩
  have he := branch_formula hp hc hu a hx
  unfold Planar
  omega

end Xinghan.Plane
