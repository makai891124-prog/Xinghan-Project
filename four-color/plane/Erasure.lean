import FreeForest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V E : Type} {a b : E → V}


abbrev leftOver (a b : E → V) (U : V → Prop) :=
  {e : E // ¬ U (a e) ∧ ¬ U (b e)}

def newLeft (a b : E → V) (U : V → Prop) (e : leftOver a b U) : {x // ¬ U x} :=
  ⟨a e.val,e.property.1⟩

def newRight (a b : E → V) (U : V → Prop) (e : leftOver a b U) : {x // ¬ U x} :=
  ⟨b e.val,e.property.2⟩

theorem remains_independent (h : IndependentEdges a b) (U : V → Prop) :
    IndependentEdges (newLeft a b U) (newRight a b U) := by
  intro r
  let z := fun e => if he : ¬ U (a e) ∧ ¬ U (b e) then r ⟨e,he⟩ else false
  obtain ⟨f,hf⟩ := h z
  refine ⟨fun v => f v.val,?_⟩
  rintro ⟨e,he⟩
  change (f (a e) ^^ f (b e)) = r ⟨e,he⟩
  rw [hf]
  exact dite_eq_left he

variable [Fintype E] [Fintype V]

def degreeMass (a b : E → V) (U : V → Prop) : ℕ :=
  ∑ e, ((if U (a e) then 1 else 0) + (if U (b e) then 1 else 0))

def withinEdges (a b : E → V) (U : V → Prop) : ℕ :=
  Fintype.card {e // U (a e) ∧ U (b e)}

omit [Fintype V] in
lemma count_predicate (p : E → Prop) [DecidablePred p] :
    Fintype.card {e // p e} = ∑ e, if p e then (1:ℕ) else 0 := by
  rw [Fintype.card_subtype,Finset.sum_boole]
  simp

omit [Fintype V] in
lemma edge_budget (a b : E → V) (U : V → Prop) :
    Fintype.card E + withinEdges a b U =
      Fintype.card (leftOver a b U) + degreeMass a b U := by
  unfold withinEdges leftOver degreeMass
  rw [count_predicate,count_predicate]
  rw [show Fintype.card E = ∑ _e : E, (1:ℕ) by simp]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : U (a e) <;> by_cases g : U (b e) <;> simp [h,g]

omit [Fintype V] in
lemma split_vertices (q : E → Prop) :
    Fintype.card {x // q x} + Fintype.card {x // ¬q x} = Fintype.card E := by
  rw [count_predicate,count_predicate,← Finset.sum_add_distrib]
  rw [show Fintype.card E = ∑ _e : E, (1:ℕ) by simp]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : q e <;> simp [h]

/-- Forest form of the induced-subtree count. It allows a disconnected
    forest, isolated vertices and arbitrary simultaneous removal of vertices. -/
theorem component_transfer (h : IndependentEdges a b) (U : V → Prop) :
    components (newLeft a b U) (newRight a b U) +
      Fintype.card {x // U x} + withinEdges a b U =
    components a b + degreeMass a b U := by
  have h1 := forest_euler h
  have h2 := forest_euler (remains_independent h U)
  have h3 := edge_budget a b U
  have h4 := split_vertices U
  omega

end Xinghan.Plane
