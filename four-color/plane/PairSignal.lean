import ChooseSides

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

open Fin.CommRing

lemma pair_zero (u : sameUnordered f c d e l) :
    fourSites c d e l (readFirst f) = 0 := by
  have q : ∀ a b : Fin 2, a+b+a+b = 0 ∧ a+b+b+a = 0 := by decide
  unfold fourSites readFirst
  rcases u with ⟨s,t⟩|⟨s,t⟩
  · rw [s,t]
    exact (q _ _).1
  · rw [s,t]
    exact (q _ _).2

variable [Fintype V]

def sideSignal (R : V → V → Prop) (x i a b c d e h l : V) :=
  testSum (allEdges (bothAway R x i)) {(a,b),(e,h)} (fourSites c d e l)

lemma outer_iff :
    exteriorRow R x i a b e h f ↔
      unlike (allEdges (bothAway R x i)) f ∧ joined {(a,b),(e,h)} f := by
  have eq : ProperOn (bothAway R x i) f ↔ unlike (allEdges (bothAway R x i)) f :=
    ⟨fun t _ q => t _ _ (Finset.mem_filter.mp q).2,fun t j k w =>
      t (j,k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩)⟩
  simp [exteriorRow,eq,joined]

theorem signal_colour (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) (u : sideSignal R x i a b c d e h l ≠ 0) :
    Boundary.Colorable R := by
  by_contra bad
  apply u
  apply (zero_test_iff (sites_linear _ _ _ _) _ _).mpr
  intro f m q
  exact pair_zero (forced_pair r s k (outer_iff.mpr ⟨m,q⟩) bad)

theorem odd_side (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l)
    (u : sideSignal R x i a b c d e h l ≠ 0) :
    ∃ f, exteriorRow R x i a b e h f ∧
      ¬ sameUnordered f c d e l ∧ Boundary.Colorable R := by
  have p : ¬(∀ f, unlike (allEdges (bothAway R x i)) f →
      joined {(a,b),(e,h)} f → fourSites c d e l (readFirst f) = 0) :=
    mt (zero_test_iff (sites_linear _ _ _ _) _ _).mpr u
  push Not at p
  obtain ⟨f,m,q,n⟩ := p
  exact ⟨f,outer_iff.mpr ⟨m,q⟩,mt pair_zero n,signal_colour r s k u⟩

end Xinghan.Plane
