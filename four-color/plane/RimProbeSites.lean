import RimProbeMatrix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

structure Apart (R : V → V → Prop) (a b : V) : Prop where
  diff : a ≠ b
  clear : ∀ {i j}, Kempe.Adj R i j → i = a ∨ i = b → j ≠ a ∧ j ≠ b

lemma apart_of_same (s : a ≠ b) (p : Kempe.Proper R f) (r : f a = f b) :
    Apart R a b := by
  refine ⟨s,?_⟩
  rintro i j e (rfl|rfl)
  · have t := proper_diff p e
    exact ⟨fun g => t (congrArg f g.symm),fun g => t (r.trans (congrArg f g.symm))⟩
  · have t := proper_diff p e
    exact ⟨fun g => t (r.symm.trans (congrArg f g.symm)),fun g => t (congrArg f g.symm)⟩

def shade (a b : V) (x y : Hue) (f : V → Hue) : V → Hue :=
  fun v => if v = a then x else if v = b then y else f v

def intact (R : V → V → Prop) (a b : V) (f : V → Hue) : Prop :=
  ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → R i j → f i ≠ f j

def allows (R : V → V → Prop) (a : V) (f : V → Hue) (x : Hue) : Prop :=
  ∀ v, Kempe.Adj R a v → x ≠ f v

lemma shade_first : shade a b x y f a = x := ite_eq_left rfl

lemma shade_second (s : a ≠ b) : shade a b x y f b = y := by
  simp [shade,s.symm]

lemma shade_else (s : c ≠ a) (e : c ≠ b) : shade a b x y f c = f c := by
  simp [shade,s,e]

lemma shade_restore (s : f a = x) (t : f b = y) : shade a b x y f = f := by
  funext v
  unfold shade
  split
  · next e => exact s.symm.trans (congrArg f e.symm)
  · split
    · next e => exact t.symm.trans (congrArg f e.symm)
    · rfl

lemma shade_last (a b : V) (x y r s : Hue) (f : V → Hue) :
    shade a b x y (shade a b r s f) = shade a b x y f := by
  funext v
  unfold shade
  split <;> simp_all

lemma shade_proper (h : Apart R a b) (t : intact R a b f)
    (r : allows R a f x) (s : allows R b f y) :
    Kempe.Proper R (shade a b x y f) := by
  have first (v : V) (e : Kempe.Adj R a v) : shade a b x y f a ≠ shade a b x y f v := by
    obtain ⟨c,d⟩ := h.clear e (.inl rfl)
    rw [shade_first,shade_else c d]
    exact r v e
  have last (v : V) (e : Kempe.Adj R b v) : shade a b x y f b ≠ shade a b x y f v := by
    obtain ⟨c,d⟩ := h.clear e (.inr rfl)
    rw [shade_second h.diff,shade_else c d]
    exact s v e
  intro i j e
  by_cases c : i = a
  · subst i; exact first j (.inl e)
  by_cases d : i = b
  · subst i; exact last j (.inl e)
  by_cases k : j = a
  · subst j; exact (first i (.inr e)).symm
  by_cases l : j = b
  · subst j; exact (last i (.inr e)).symm
  rw [shade_else c d,shade_else k l]
  exact t i j c d k l e

end Frontier

end Xinghan.Plane
