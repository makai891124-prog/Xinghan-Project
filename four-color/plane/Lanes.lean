import FiveGradient

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V : Type} {P : V → V} {S : V → V → Prop} {a b c x y : V}


/-- Oriented passages onLane a family of chains and circuits. Reversal
    exchanges the two ports of the same station. -/
structure Lanes (P : V → V) (S : V → V → Prop) : Prop where
  undo : ∀ x, P (P x) = x
  move : ∀ x, P x ≠ x
  forward : ∀ {x y z}, S x y → S x z → y = z
  back : ∀ {x y}, S x y → S (P y) (P x)
  openEnd : ∀ x, ¬ S x (P x)

inductive Steps (S : V → V → Prop) : ℕ → V → V → Prop
  | stay (x : V) : Steps S 0 x x
  | go {n : ℕ} {x y z : V} : S x y → Steps S n y z → Steps S (n+1) x z

lemma last_step {n : ℕ} (p : Steps S (n+1) a b) : ∃ z, Steps S n a z ∧ S z b := by
  induction n generalizing a b with
  | zero =>
    cases p with
    | go h p =>
      cases p
      exact ⟨_,.stay _,h⟩
  | succ n ih =>
    cases p with
    | go h p =>
      obtain ⟨z,p,e⟩ := ih p
      exact ⟨z,.go h p,e⟩

lemma extend_steps {n : ℕ} (p : Steps S n a b) (e : S b c) : Steps S (n+1) a c := by
  induction p with
  | stay => exact .go e (.stay _)
  | go h _ ih => exact .go h (ih e)

lemma paths_count (p : connect S a b) : ∃ n, Steps S n a b := by
  induction p with
  | refl => exact ⟨_,.stay _⟩
  | tail _ e ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,extend_steps p e⟩

lemma as_path {n : ℕ} (p : Steps S n a b) : connect S a b := by
  induction p with
  | stay => exact connect_refl _
  | go e _ ih => exact connect_trans (connect_of_rel e) ih

lemma backward (h : Lanes P S) (p : connect S a b) : connect S (P b) (P a) := by
  induction p with
  | refl => exact connect_refl _
  | tail _ e ih => exact connect_trans (connect_of_rel (h.back e)) ih

lemma unroll_steps (h : Lanes P S) (n : ℕ) (x : V) : ¬ Steps S n x (P x) := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    intro p
    cases n with
    | zero =>
      have he : ∀ {v w : V}, Steps S 0 v w → v = w := by intro v w h;cases h;rfl
      exact h.move x (he p).symm
    | succ n =>
      obtain ⟨z,p0,e⟩ := last_step p
      cases p0 with
      | stay => exact h.openEnd _ e
      | @go k u v w t tail =>
        have ec := h.back e
        rw [h.undo] at ec
        have ev := h.forward t ec
        have ew := (congrArg P ev).trans (h.undo _)
        rw [← ew] at tail
        exact ih k (by omega) v tail

/-- A directed walk can never reach the reversed copy of its starting
    station. Peeling off its two ends would shorten a first example. -/
theorem never_reversed (h : Lanes P S) (x : V) : ¬ connect S x (P x) := by
  intro p
  obtain ⟨n,q⟩ := paths_count p
  exact unroll_steps h n x q

def onLane (S : V → V → Prop) (a b : V) := connect S a b ∨ connect S b a

lemma forward_compare (h : Lanes P S) (p : connect S a b) (q : connect S a c) :
    onLane S b c := by
  obtain ⟨n,p⟩ := paths_count p
  induction p generalizing c with
  | stay => exact Or.inl q
  | go e f ih =>
    obtain ⟨m,q⟩ := paths_count q
    cases q with
    | stay => exact Or.inr (as_path (.go e f))
    | go t q =>
      have he := h.forward e t
      subst_vars
      exact ih (as_path f) (as_path q)

lemma reverse_same (h : Lanes P S) (p : onLane S a b) : onLane S (P a) (P b) :=
  p.elim (fun e => Or.inr (backward h e)) (fun e => Or.inl (backward h e))

theorem along_join (h : Lanes P S) (p : onLane S a b) (q : onLane S b c) : onLane S a c := by
  rcases p with p|p <;> rcases q with q|q
  · exact Or.inl (connect_trans p q)
  · have f := reverse_same h (forward_compare h (backward h p) (backward h q))
    rwa [h.undo,h.undo] at f
  · exact forward_compare h p q
  · exact Or.inr (connect_trans q p)

end Xinghan.Plane
