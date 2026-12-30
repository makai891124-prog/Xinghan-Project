import RimProbeWordsExact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {a b c d : Hue} {f : (I → Hue) → Hue} {x y : I → Hue}

/-- Two lists of colour readings are adjacent if they disagree in every
    coordinate, as required on the endpoints of a common edge. -/
def allApart (x y : I → Hue) := ∀ i, x i ≠ y i

def combines (f : (I → Hue) → Hue) :=
  ∀ ⦃x y⦄, allApart x y → f x ≠ f y

def barInk (f : (I → Hue) → Hue) (c : Hue) := f (fun _ => c)

lemma combines.one (k : combines f) : Injective (barInk f) := by
  intro i j e
  by_contra w
  exact k (x:=fun _ => i) (y:=fun _ => j) (fun _ => w) e

lemma combines.all (k : combines f) : Surjective (barInk f) :=
  (Finite.injective_iff_surjective).mp k.one

theorem combines.read (k : combines f) (x : I → Hue) :
    ∃ i, f x = barInk f (x i) := by
  obtain ⟨b,e⟩ := k.all (f x)
  by_contra! r
  exact k (x:=x) (y:=fun _ => b)
    (fun i v => r i (by rw [v,e])) e.symm

def followsAt (f : (I → Hue) → Hue) (S : Finset I) :=
  ∀ z : I → Hue, ∀ b, f z = barInk f b → ∃ i ∈ S, z i = b

def cutInk (S : Finset I) (a b : Hue) (i : I) := if i ∈ S then a else b

lemma combines.cut (k : combines f) (S : Finset I) (a b : Hue) :
    f (cutInk S a b) = barInk f a ∨ f (cutInk S a b) = barInk f b := by
  obtain ⟨i,t⟩ := k.read (cutInk S a b)
  unfold cutInk at t ⊢
  by_cases e : i ∈ S
  · exact .inl (by simpa only [ite_eq_left e] using t)
  exact .inr (by simpa only [ite_eq_right e] using t)

lemma combines.cross {S : Finset I} (k : combines f) (h : a ≠ b)
    (m : f (cutInk S a b) = barInk f a) (w : c ≠ a) :
    f (cutInk S c a) = barInk f c := by
  refine (k.cut S c a).resolve_right ?_
  intro e
  apply k (x:=cutInk S c a) (y:=cutInk S a b) _ (e.trans m.symm)
  intro i
  unfold cutInk
  split
  · exact w
  exact h
end Frontier

end Xinghan.Plane
