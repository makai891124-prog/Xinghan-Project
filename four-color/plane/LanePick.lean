import Lanes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V : Type} {P : V → V} {S : V → V → Prop} {a b c x y : V}


def startPort (S : V → V → Prop) (a : V) : Prop := ∀ b, ¬ S b a

def laneSet (P : V → V) (S : V → V → Prop) (a : V) : Set V :=
  {b | onLane S a b ∨ onLane S (P a) b}

lemma lane_refl (S : V → V → Prop) (x : V) : onLane S x x := Or.inl (connect_refl _)

lemma lane_apart (h : Lanes P S) (a : V) : ¬ onLane S a (P a) := by
  rintro (p|p)
  · exact never_reversed h a p
  · apply never_reversed h (P a)
    rwa [h.undo]

lemma lane_mem (P : V → V) (S : V → V → Prop) (x : V) : x ∈ laneSet P S x :=
  Or.inl (lane_refl _ _)

lemma lane_same (h : Lanes P S) (e : onLane S a b) : laneSet P S a = laneSet P S b := by
  have f := reverse_same h e
  ext x
  constructor
  · rintro (g|g)
    · exact Or.inl (along_join h e.symm g)
    · exact Or.inr (along_join h f.symm g)
  · rintro (g|g)
    · exact Or.inl (along_join h e g)
    · exact Or.inr (along_join h f g)

lemma lane_turn (h : Lanes P S) (a : V) : laneSet P S (P a) = laneSet P S a := by
  ext x
  change (onLane S (P a) x ∨ onLane S (P (P a)) x) ↔ _
  rw [h.undo,or_comm]
  rfl

lemma start_eq {x y : V} (hy : startPort S y) (p : connect S x y) : x = y := by
  cases p with
  | refl => rfl
  | tail _ e => exact False.elim (hy _ e)

lemma start_forward (ha : startPort S a) (p : onLane S a b) : connect S a b := by
  rcases p with h|h
  · exact h
  · rw [start_eq ha h]

def preferred (P : V → V) (S : V → V → Prop) (a : V) : Set V :=
  {b | b ∈ laneSet P S a ∧ ((∃ x ∈ laneSet P S a, startPort S x) → startPort S b)}

lemma prefer_exists (P : V → V) (S : V → V → Prop) (a : V) :
    ∃ x, x ∈ preferred P S a := by
  by_cases e : ∃ x ∈ laneSet P S a, startPort S x
  · obtain ⟨x,he,hx⟩ := e
    exact ⟨x,he,fun _ => hx⟩
  · exact ⟨a,lane_mem _ _ _,fun t => (e t).elim⟩

def reference (P : V → V) (S : V → V → Prop) (a : V) :=
  Classical.choose (prefer_exists P S a)

lemma reference_mem (P : V → V) (S : V → V → Prop) (a : V) :
    reference P S a ∈ preferred P S a := Classical.choose_spec (prefer_exists P S a)

lemma reference_eq (e : laneSet P S a = laneSet P S b) :
    reference P S a = reference P S b := by
  have h : preferred P S a = preferred P S b := by unfold preferred;rw [e]
  have act {A B : Set V} (hA : ∃ x, x ∈ A) (hB : ∃ x, x ∈ B) (eq : A = B) :
      Classical.choose hA = Classical.choose hB := by subst B;rfl
  exact act _ _ h

def laneGate (P : V → V) (S : V → V → Prop) (f : V → Bool) (a : V) : Bool :=
  if onLane S a (reference P S a) then f (reference P S a) else !(f (reference P S a))

theorem gate_same (h : Lanes P S) (f : V → Bool) (e : onLane S a b) :
    laneGate P S f a = laneGate P S f b := by
  have he (x) : onLane S a x ↔ onLane S b x :=
    ⟨along_join h e.symm,along_join h e⟩
  unfold laneGate
  simp only [reference_eq (lane_same h e),he]

theorem gate_turn (h : Lanes P S) (f : V → Bool) (a : V) :
    laneGate P S f (P a) = !(laneGate P S f a) := by
  have he : onLane S (P a) (reference P S a) ↔ ¬ onLane S a (reference P S a) := by
    constructor
    · intro p q
      exact lane_apart h _ (along_join h q p.symm)
    · intro ne
      exact Or.resolve_left (reference_mem P S a).1 ne
  unfold laneGate
  rw [reference_eq (lane_turn h a)]
  by_cases e : onLane S a (reference P S a) <;> simp [he,e]

end Xinghan.Plane
