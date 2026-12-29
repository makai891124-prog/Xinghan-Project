import Erasure

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D} {b : D → Bool} {u v : D → Digit}


abbrev Site (G : Hypermap D) := Parts (frel G.node)
abbrev Side (G : Hypermap D) := Parts (frel G.edge)
abbrev site (G : Hypermap D) : D → Site G := block (frel G.node)
abbrev side (G : Hypermap D) : D → Side G := block (frel G.edge)

def flagAt (G : Hypermap D) : Side G → D := surjInv (block_surj (frel G.edge))

lemma side_flag (G : Hypermap D) (e : Side G) : side G (flagAt G e) = e :=
  surjInv_eq (block_surj _) _

abbrev Mobile (G : Hypermap D) (b : D → Bool) :=
  {e : Side G // free G b (flagAt G e)}

def tailSite (G : Hypermap D) (b : D → Bool) (e : Mobile G b) :=
  site G (flagAt G e.val)

def headSite (G : Hypermap D) (b : D → Bool) (e : Mobile G b) :=
  site G (G.edge (flagAt G e.val))

abbrev Tribe (G : Hypermap D) (b : D → Bool) :=
  Parts (linkEnds (tailSite G b) (headSite G b))

def tribe (G : Hypermap D) (b : D → Bool) (x : D) : Tribe G b :=
  block (linkEnds (tailSite G b) (headSite G b)) (site G x)

variable [Fintype D]

lemma same_site (G : Hypermap D) (x : D) : site G (G.node x) = site G x :=
  ((block_eq (fconnect_sym G.nodeI) _ _).mpr (fconnect1 _ _)).symm

lemma same_side (G : Hypermap D) (x : D) : side G (G.edge x) = side G x :=
  ((block_eq (fconnect_sym G.edgeI) _ _).mpr (fconnect1 _ _)).symm

lemma two_flags (h : G.Plain) {x y : D} (he : side G x = side G y) :
    y = x ∨ y = G.edge x := by
  have hy : fconnect G.edge x y := (block_eq (fconnect_sym G.edgeI) _ _).mp he
  clear he
  induction hy with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    rw [← e]
    rcases ih with h0|h1
    · exact Or.inr (congrArg G.edge h0)
    · exact Or.inl ((congrArg G.edge h1).trans (G.plain_eq h x))

lemma mobile_iff (h : G.Plain) (b : D → Bool) (x : D) :
    free G b (flagAt G (side G x)) ↔ free G b x := by
  rcases two_flags h (side_flag G (side G x)).symm with he|he
  · rw [he]
  · rw [he,free,free,G.plain_eq h,and_comm]

lemma on_sites {S : Type} {k : D → S} (hc : ∀ x, k (G.node x) = k x) :
    ∃ f : Site G → S, ∀ x, f (site G x) = k x := by
  let rep := surjInv (block_surj (frel G.node))
  refine ⟨fun z => k (rep z),fun x => ?_⟩
  have inv {a d : D} (p : fconnect G.node a d) : k a = k d := by
    induction p with
    | refl => rfl
    | tail _ e ih => rw [← e,hc,ih]
  exact inv ((block_eq (fconnect_sym G.nodeI) _ _).mp (surjInv_eq (block_surj _) _))

/-- The freedom provided by planar integration gives a genuine forest
    on the vertices of the cubic network. No acyclicity axiom is supplied. -/
theorem mobile_forest (hp : G.Planar) (h : G.Plain) (ht : Spans G b) :
    IndependentEdges (tailSite G b) (headSite G b) := by
  intro r
  let s := fun e : Side G => if he : free G b (flagAt G e) then r ⟨e,he⟩ else false
  obtain ⟨k,hk,he⟩ := forest_assignment hp h ht (fun x => s (side G x))
    (fun x => congrArg s (same_side G x))
  obtain ⟨f,hf⟩ := on_sites hk
  refine ⟨f,?_⟩
  rintro ⟨e,ha⟩
  change (f (site G (flagAt G e)) ^^ f (site G (G.edge (flagAt G e)))) = _
  rw [hf,hf,he _ ha,side_flag]
  have se : s e = r ⟨e,ha⟩ := dite_eq_left ha
  rw [se]
  exact (show ∀ p q : Bool, (p ^^ (q ^^ p)) = q by decide) _ _

theorem mobile_euler (hp : G.Planar) (h : G.Plain) (ht : Spans G b) :
    Fintype.card (Mobile G b) + Fintype.card (Tribe G b) = Fintype.card (Site G) := by
  unfold Tribe
  rw [count_parts (linkEnds _ _)]
  exact forest_euler (mobile_forest hp h ht)

theorem mobile_transfer (hp : G.Planar) (h : G.Plain) (ht : Spans G b) (U : Site G → Prop) :
    components (newLeft (tailSite G b) (headSite G b) U)
        (newRight (tailSite G b) (headSite G b) U) +
      Fintype.card {x // U x} + withinEdges (tailSite G b) (headSite G b) U =
    Fintype.card (Tribe G b) + degreeMass (tailSite G b) (headSite G b) U := by
  unfold Tribe
  rw [count_parts (linkEnds _ _)]
  exact component_transfer (mobile_forest hp h ht) U

end Xinghan.Plane
