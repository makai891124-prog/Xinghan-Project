import LaneParity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


abbrev Port (G : Hypermap D) (u : D → Fifth) := {x : D // repeated G u x}

def partner (G : Hypermap D) (u : D → Fifth) (x : D) : D :=
  if u x = u (G.node x) then G.node x else G.node (G.node x)

lemma partner_value {x : D} (hx : repeated G u x) : u (partner G u x) = u x := by
  rw [partner]
  split
  next e => exact e.symm
  next e => exact (hx.resolve_left e).symm

variable [Fintype D]

omit [Fintype D] in
lemma linked_pair (hu : Flow5 G u) (x : D) :
    (u x = u (G.node x) ∧ u (G.node x) ≠ u (G.node (G.node x))) ∨
    (u x = u (G.node (G.node x)) ∧ u x ≠ u (G.node x)) ∨
    (u (G.node x) = u (G.node (G.node x)) ∧ u x ≠ u (G.node x)) := by
  have e := eq_neg_of_add_eq_zero_right (hu.node x)
  have ne := hu.active (G.node (G.node x))
  rw [e] at ne ⊢
  exact flow_triple _ _ (hu.active _) (hu.active _) ne

lemma partner_repeats (h : G.Cubic) {x : D} (hx : repeated G u x) :
    repeated G u (partner G u x) := by
  rw [partner]
  split
  next e => exact Or.inr ((e.symm).trans (congrArg u (G.cubic_eq h x).symm))
  next e =>
    apply Or.inl
    rw [G.cubic_eq h]
    exact (hx.resolve_left e).symm

def oppositePort (h : G.Cubic) (x : Port G u) : Port G u :=
  ⟨partner G u x.val,partner_repeats h x.property⟩

lemma port_turn (h : G.Cubic) (hu : Flow5 G u) (x : Port G u) :
    oppositePort h (oppositePort h x) = x := by
  obtain ⟨x,hx⟩ := x
  apply Subtype.ext
  change partner G u (partner G u x) = x
  have eq : partner G u x = (if u x = u (G.node x) then G.node x else G.node (G.node x)) := rfl
  rw [eq]
  split
  next e =>
    have ne : u (G.node x) ≠ u (G.node (G.node x)) := by
      rcases linked_pair hu x with h1|h2|h3
      · exact h1.2
      · exact (h2.2 e).elim
      · exact (h3.2 e).elim
    rw [partner,ite_eq_right ne,G.cubic_eq h]
  next e =>
    rw [partner,G.cubic_eq h,ite_eq_left (hx.resolve_left e).symm]

lemma port_diff (h : G.Cubic) (x : Port G u) : oppositePort h x ≠ x := by
  intro e
  have he : partner G u x.val = x.val := congrArg Subtype.val e
  have ne := (G.cubicP.mp h x.val (Set.mem_univ _)).2
  rw [partner] at he
  split at he
  · exact ne he
  · have eq := congrArg G.node he
    rw [G.cubic_eq h] at eq
    exact ne eq.symm

def fiveStep (h : G.Cubic) (x y : Port G u) : Prop :=
  G.edge (oppositePort h x).val = y.val

theorem five_lanes (h : G.PlainCubic) (hu : Flow5 G u) :
    Lanes (oppositePort (u := u) h.cubic) (fiveStep h.cubic) := by
  refine ⟨port_turn _ hu,port_diff _,?_,?_,?_⟩
  · intro x y z e f
    exact Subtype.ext (Eq.trans (Eq.symm e) f)
  · intro x y e
    rw [fiveStep,port_turn _ hu]
    rw [fiveStep] at e
    rw [←e,G.plain_eq h.plain]
  · intro x
    exact (G.plainP.mp h.plain _ (Set.mem_univ _)).2

def phase5 (a : Fifth) : Bool := decide (a = 1 ∨ a = 2)

def clock5 (x : Port G u) := phase5 (u x.val)

lemma flips5 : ∀ a : Fifth, a ≠ 0 → phase5 (-a) = !(phase5 a) := by decide

theorem five_rhythm (h : G.Cubic) (hu : Flow5 G u) :
    Rhythm (oppositePort (u := u) h) (fiveStep h) clock5 := by
  constructor
  · intro x
    exact congrArg phase5 (partner_value x.property)
  · intro x y e
    have ht : u (oppositePort h x).val = u x.val := partner_value x.property
    rw [fiveStep] at e
    rw [clock5,clock5,←e,hu.edge,ht,flips5 _ (hu.active _)]

end Xinghan.Plane
