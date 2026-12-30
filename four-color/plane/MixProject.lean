import MixProgress

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}


variable {L : Network D V}

def project (S : Set V) (i : V) : Option S :=
  if h : i ∈ S then some ⟨i,h⟩ else none

def shrink (L : Network D V) (S : Set V) : Network D (Option S) where
  src x := project S (L.src x)
  rev := L.rev
  undo := L.undo

def clip (L : Network D V) (S : Set V) (w : D → ℚ) (x : D) : ℚ :=
  if L.src x ∈ S ∨ L.dst x ∈ S then w x else 0

lemma proj_mem (h : i ∈ S) : project S i = some ⟨i,h⟩ := dite_eq_left h

lemma proj_out (h : i ∉ S) : project S i = none := dite_eq_right h

lemma proj_inj (h : i ∈ S) (e : project S i = project S j) : i = j := by
  by_cases n : j ∈ S
  · rw [proj_mem h,proj_mem n] at e
    exact congrArg Subtype.val (Option.some.inj e)
  rw [proj_mem h,proj_out n] at e
  contradiction

lemma proj_none : project S i = none ↔ i ∉ S := by
  refine ⟨?_,proj_out⟩
  intro e h
  rw [proj_mem h] at e
  contradiction

lemma proj_some {k : S} : project S i = some k ↔ i = k.val := by
  rw [← show project S k.val = some k from proj_mem k.property]
  exact ⟨fun e => (proj_inj k.property e.symm).symm,congrArg _⟩

lemma clip_in (h : L.src x ∈ S) : clip L S w x = w x := ite_eq_left (Or.inl h)

lemma clip_to (h : L.dst x ∈ S) : clip L S w x = w x := ite_eq_left (Or.inr h)

lemma clip_loop (p : ∀ x, L.src x = L.dst x → w x = 0) (x : D)
    (e : (shrink L S).src x = (shrink L S).dst x) : clip L S w x = 0 := by
  change project S (L.src x) = project S (L.dst x) at e
  rw [clip]
  split
  next d =>
    apply p
    rcases d with h|h
    · exact proj_inj h e
    exact (proj_inj h e.symm).symm
  rfl

end Marginal

end Xinghan.Plane
