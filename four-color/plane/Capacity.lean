import Choices
import Census

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


def signedBits (I : Type) : (I → Bool) ≃ {s : I → Digit // Live s} := by
  let read := fun k : I → Bool =>
    (⟨fun i => turnBit (k i),fun i => bit_live _⟩ : {s : I → Digit // Live s})
  refine Equiv.ofBijective read ⟨?_,?_⟩
  · intro k l e
    funext i
    exact (show ∀ x y, turnBit x = turnBit y → x = y by decide) _ _
      (congrFun (congrArg Subtype.val e) i)
  · rintro ⟨s,hs⟩
    refine ⟨fun i => decide (s i = 1),Subtype.ext (funext fun i => ?_)⟩
    exact (show ∀ z : Digit, z ≠ 0 → turnBit (decide (z = 1)) = z by decide) _ (hs i)

variable [Fintype D]

theorem choices_count (h : G.PlainCubic) (hb : Pins G b) (hu : Flux G b u) :
    Fintype.card {v // Flux G b v} = 2 ^ Fintype.card (Tribe G b) := by
  rw [← Fintype.card_congr ((signedBits _).trans (componentChoices h hb hu)),
    Fintype.card_fun,Fintype.card_bool]

/-- Exact count before imposing balance. The formula holds even for
    disconnected or empty maps. -/
theorem forest_mass (hp : G.Planar) (h : G.PlainCubic) (hb : Pins G b) (ht : Spans G b) :
    Fintype.card {v // Flux G b v} * 2 ^ fcard G.face Set.univ =
      2 ^ (pinWeight b + 2 * nComp G.glink Set.univ) := by
  obtain ⟨u,hu⟩ := first_flux hp h.plain ht
  rw [choices_count h hb hu,← pow_add,tribe_budget hp h.plain hb ht]

/-- All fibres of the marked readout map, not just its zero fibre,
    may be tested using one column per tree, without silent variables. -/
theorem exact_controls (h : G.PlainCubic) (hb : Pins G b) (hu : Flux G b u)
    (c : D → Digit) (r : List D) (l : List (Tribe G b)) (all : ∀ i, i ∈ l) :
    (∃ v, Flux G b v ∧ ∀ x ∈ r, balanceAt G v x = c x) ↔
    ∃ q, q.Sublist l ∧
      mixed q (product (testRows (matrix G u (tribe G b)) c r)) (fun _ => 1) ≠ 0 := by
  have hs : Live (fun _ : Tribe G b => 1) := fun _ => (show (1 : Digit) ≠ 0 by decide)
  rw [← coefficient_iff _ _ _ hs l all]
  constructor
  · rintro ⟨v,hv,hbal⟩
    obtain ⟨s,ha,e⟩ := scale_complete h.cubic hb hu hv
    refine ⟨s,ha,?_⟩
    intro x hx
    rw [← read_matrix,e]
    exact hbal _ hx
  · rintro ⟨s,ha,he⟩
    refine ⟨_,vary_flux hu (tribe_grouped h.plain hu) ha,?_⟩
    intro x hx
    rw [read_matrix]
    exact he x hx

lemma equalities_needed (hp : G.Planar) (h : G.Plain) (hb : Pins G b) (ht : Spans G b)
    (r : ℕ) :
    2*r ≤ Fintype.card (Tribe G b) ↔
    2*r + fcard G.face Set.univ ≤ pinWeight b + 2 * nComp G.glink Set.univ := by
  rw [← tribe_budget hp h hb ht]
  omega

end Xinghan.Plane
