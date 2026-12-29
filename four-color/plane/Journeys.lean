import TallClock

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {r : D → D → ℤ → Prop} {x y z : D} {a b : ℤ}


/-- Directed walks with integer rewards. A return need not refund the cost. -/
inductive Journey (r : D → D → ℤ → Prop) : D → D → ℤ → Prop
  | halt (x : D) : Journey r x x 0
  | next {x y z : D} {m v : ℤ} : Journey r x y m → r y z v → Journey r x z (m+v)

def ReverseExists (r : D → D → ℤ → Prop) : Prop :=
  ∀ x y w, r x y w → ∃ v, r y x v

def Permits (r : D → D → ℤ → Prop) (p : D → ℤ) : Prop :=
  ∀ x y w, r x y w → p x + w ≤ p y

def Nonpositive (r : D → D → ℤ → Prop) : Prop :=
  ∀ x w, Journey r x x w → w ≤ 0

lemma join_journey (h : Journey r x y a) (k : Journey r y z b) : Journey r x z (a+b) := by
  induction k with
  | halt => rw [add_zero];exact h
  | next _ e ih => rw [←add_assoc];exact .next ih e

lemma journey_bound {p : D → ℤ} (h : Permits r p) (l : Journey r x y a) :
    p x + a ≤ p y := by
  induction l with
  | halt => rw [add_zero]
  | next _ e ih =>
    have t := h _ _ _ e
    omega

lemma bounded_journeys {p : D → ℤ} (h : Permits r p) : Nonpositive r := by
  intro i w t
  have e := journey_bound h t
  omega

def unweight (r : D → D → ℤ → Prop) (x y : D) : Prop := ∃ w, r x y w

lemma unweight_both (hr : ReverseExists r) : ConnectSym (unweight r) := by
  intro i j t
  induction t with
  | refl => exact connect_refl _
  | tail _ e ih =>
    obtain ⟨w,hw⟩ := e
    exact connect_trans (connect_of_rel (show unweight r _ _ from hr _ _ _ hw)) ih

lemma journey_exists (h : connect (unweight r) x y) : ∃ w, Journey r x y w := by
  induction h with
  | refl => exact ⟨_,.halt _⟩
  | tail _ e ih =>
    obtain ⟨w,hw⟩ := e
    obtain ⟨v,hv⟩ := ih
    exact ⟨_,.next hv hw⟩

/-- Difference constraints on any system with return edges. One can maximize
    independently in every component, without a finiteness assumption on D. -/
theorem journey_potential (hr : ReverseExists r) :
    (∃ p, Permits r p) ↔ Nonpositive r := by
  constructor
  · rintro ⟨p,hp⟩
    exact bounded_journeys hp
  · intro hc
    let rt := surjInv (block_surj (unweight r))
    let o := fun x => rt (block (unweight r) x)
    have hs := unweight_both hr
    have best (i : D) : ∃ v, Journey r (o i) i v ∧ ∀ w, Journey r (o i) i w → w ≤ v := by
      have chain : connect (unweight r) (o i) i :=
        (block_eq hs _ _).mp (surjInv_eq (block_surj (unweight r)) _)
      apply Int.exists_greatest_of_bdd _ (journey_exists chain)
      obtain ⟨u,hu⟩ := journey_exists (hs _ _ chain)
      refine ⟨-u,fun w hw => ?_⟩
      have e := hc _ _ (join_journey hw hu)
      omega
    choose p hp using best
    refine ⟨p,fun i j w e => ?_⟩
    apply (hp j).2
    have h : block (unweight r) i = block (unweight r) j :=
      (block_eq hs _ _).mpr (connect_of_rel ⟨w,e⟩)
    unfold o
    rw [←h]
    exact .next (hp i).1 e

end Xinghan.Plane
