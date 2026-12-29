import Cyclic

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {D : Type} {G : Hypermap D}

variable {u : D → Fifth} {s : D → Bool}


/-- Long differences are 2 and -2 in the five-element field.
    Short differences will be copied regardless of their marks. -/
def Long5 (x : Fifth) : Prop := x = 2 ∨ x = -2

def shrink (x : Fifth) (b : Bool) : Quad :=
  if x = 1 then 1 else if x = -1 then -1 else
  if b then (if x = 2 then 1 else -1) else 2

lemma long_neg : ∀ x, Long5 (-x) ↔ Long5 x := by unfold Long5;decide
lemma shrink_live : ∀ x b, shrink x b ≠ 0 := by decide

lemma shrink_edge : ∀ x b c, x ≠ 0 → (Long5 x → c = b) →
    shrink (-x) c = -shrink x b := by unfold Long5;decide

lemma shrink_pair : ∀ a b, a ≠ 0 →
  shrink a b + shrink a (!b) + shrink (-(a+a)) false = 0 := by decide

/-- Agreement on the long differences will suffice. At a short
    difference the two ends are allowed to make incompatible choices. -/
def HalfMatch (G : Hypermap D) (u : D → Fifth) (s : D → Bool) : Prop :=
  Duet G u s ∧ ∀ x, Long5 (u x) → s (G.edge x) = s x

lemma repeat_balance {a b c : Fifth} {i j k : Bool} (ha : a ≠ 0) (s : a+b+c = 0)
    (e : a = b) (h : oneOf i j k) (hk : k = false) :
    shrink a i + shrink b j + shrink c k = 0 := by
  subst b
  subst k
  have hj : j = (!i) :=
    (show ∀ i j, oneOf i j false → j = (!i) by unfold oneOf;decide) i j h
  rw [hj,eq_neg_of_add_eq_zero_right s,shrink_pair _ _ ha]

variable [Fintype D]

lemma at_long_or_short (h : G.Cubic) (hu : Flow5 G u) (hs : Duet G u s) (x : D)
    (e : u x = u (G.node x)) (ne : u (G.node x) ≠ u (G.node (G.node x))) :
    shrink (u x) (s x) + shrink (u (G.node x)) (s (G.node x)) +
      shrink (u (G.node (G.node x))) (s (G.node (G.node x))) = 0 := by
  apply repeat_balance (hu.active x) (hu.node x) e (at_pair h hs x e ne)
  apply Bool.eq_false_iff.mpr
  intro hv
  have ht := hs.1 _ hv
  rw [repeated,G.cubic_eq h] at ht
  exact ht.elim (fun q => ne (e.symm.trans q.symm)) (fun q => ne q.symm)

theorem half_flow (h : G.Cubic) (hu : Flow5 G u) (hs : HalfMatch G u s) :
    Flow4 G (fun x => shrink (u x) (s x)) := by
  refine ⟨fun x => shrink_live _ _,?_,?_⟩
  · intro x
    rw [hu.edge]
    exact shrink_edge _ _ _ (hu.active _) (hs.2 x)
  · intro x
    rcases linked_pair hu x with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
    · exact at_long_or_short h hu hs.1 x e f
    · have ht := at_long_or_short h hu hs.1 (G.node (G.node x))
      rw [G.cubic_eq h] at ht
      rw [add_comm _ (shrink (u (G.node (G.node x))) _),←add_assoc]
      exact ht e.symm f
    · have ht := at_long_or_short h hu hs.1 (G.node x)
      rw [G.cubic_eq h] at ht
      rw [add_assoc,add_comm]
      exact ht e (fun t => f (e.trans t).symm)

theorem half_colour (hp : G.Planar) (h : G.PlainCubic) (hu : Flow5 G u)
    (hs : HalfMatch G u s) : G.FourColorable :=
  colour_cyclic hp h (half_flow h.cubic hu hs)

end Xinghan.Plane
