import OnePair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

/-- No colouring data in this list of graph-theoretic restrictions. -/
structure Restricted (R : V → V → Prop) (S : Finset V) : Prop where
  simple : Neighbours R
  drawn : Drawn R
  names : CoversNames R S
  low : ∀ x ∈ S, 5 ≤ (friends R S x).card
  many : 12 + (∑ x ∈ S, ((friends R S x).card - 6)) ≤ (degreeFive R S).card
  ring : ∀ x ∈ degreeFive R S, RingData R (friends R S x)
  clique : ∀ K ⊆ S, K.card = 4 → ¬ CompleteWithin R K
  cuts : ∀ K ⊆ S, ∀ t : V, CompleteWithin R (K.erase t) → ¬ separatedBy R S K

theorem first_restrictions (z : CriticalNet R S) : Restricted R S :=
  ⟨z.simple,z.drawn,z.names,(recorded_data z).low,twelve_sites z,fun _ h => local_ring z h,
   fun _ sub n => no_clique_four z sub n,fun _ sub _ q => no_almost_clique z sub q⟩

theorem outside_triple [Fintype V] (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (p : OnePair R x i K) (e : Remnant R K E) :
    let F := (shadesAt K b).filter (unlike E)
    F.card = 3 * (F.filter fun f => f a = f b).card :=
  three_sides z k ne (outside_family z k ne p e)

theorem must_vanish [Fintype V] (z : CriticalNet R S) (k : Shared (asGraph z.simple) x i a b)
    (ne : a ≠ b) (p : OnePair R x i K) (e : Remnant R K E) : spanSum K b E = 0 := by
  have n := neighbour_clear p k.xb (z.simple.diff _ _ k.ib)
  rw [←spanning_count n e.outside]
  exact vanish_three ⟨_,outside_triple z k ne p e⟩

/-- An undirected edge and two different common neighbours, a set inducing just
    that edge, and a nonzero alternating sum on the remaining edges. -/
def WitnessSum (R : V → V → Prop) (h : Neighbours R) :=
  ∃ x i a b K E, Shared (asGraph h) x i a b ∧ a ≠ b ∧
    OnePair R x i K ∧ Remnant R K E ∧ spanSum K b E ≠ 0

def SpanningGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    ∀ h : Restricted R S, WitnessSum R h.simple

theorem signs_of_spanning (solution : SpanningGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨x,i,a,b,K,E,k,ne,p,e,t⟩ := solution R S (first_restrictions z)
  exact t (must_vanish z k ne p e)

theorem real_plane_of_spanning (solution : SpanningGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_spanning solution)

end Xinghan.Plane
