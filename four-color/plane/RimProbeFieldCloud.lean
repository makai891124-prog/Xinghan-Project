import RimProbeTreeWhole

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}

def joinHue (i j k : Hue) := if k = j then i else k

def sameOutside (i j : Hue) (f g : V → Hue) : Prop :=
  ∀ v, joinHue i j (f v) = joinHue i j (g v)

def edgeLegal (E : Finset (V × V)) (f : V → Hue) : Prop :=
  ∀ e ∈ E, f e.1 ≠ f e.2

structure SwapFamily (E : Finset (V × V)) (A : Finset (V → Hue)) : Prop where
  legal : ∀ f ∈ A, edgeLegal E f
  refill : ∀ f ∈ A, ∀ g, edgeLegal E g → ∀ i j, sameOutside i j f g → g ∈ A

def indifferent (i j : Hue) (p : (V → Hue) → K) :=
  ∀ f g, sameOutside i j f g → p f = p g

def pairCloud (K : Type) [CommRing K] (i j : Hue) (A : Finset (V → Hue)) (f : V → Hue) : K :=
  if ∃ g ∈ A, sameOutside i j g f then 1 else 0

lemma pairCloud.flat (K : Type) [CommRing K] (i j : Hue) (A : Finset (V → Hue)) :
    indifferent i j (pairCloud K i j A) := by
  intro f g e
  have t : (∃ w ∈ A, sameOutside i j w f) ↔ ∃ w ∈ A, sameOutside i j w g := by
    constructor
    · rintro ⟨w,d,h⟩
      exact ⟨w,d,fun v => (h v).trans (e v)⟩
    rintro ⟨w,d,h⟩
    exact ⟨w,d,fun v => (h v).trans (e v).symm⟩
  simp only [pairCloud,t]

def flipOne (a : V) (i j : Hue) : Equiv (V → Hue) (V → Hue) :=
  Equiv.piCongrRight (fun v => if v = a then Equiv.swap i j else Equiv.refl Hue)

lemma flipOne.here (a : V) (f : V → Hue) (i j : Hue) :
    flipOne a i j f a = Equiv.swap i j (f a) := by
  simp [flipOne]

lemma flipOne.there {a v : V} (t : v ≠ a) (f : V → Hue) (i j : Hue) :
    flipOne a i j f v = f v := by
  simp [flipOne,t]

lemma flipOne.same (a : V) (f : V → Hue) (i j : Hue) :
    sameOutside i j f (flipOne a i j f) := by
  intro v
  by_cases t : v = a
  · subst v
    rw [flipOne.here]
    by_cases l : f a = i
    · simp [l,joinHue]
    by_cases q : f a = j
    · simp [q,joinHue]
    rw [Equiv.swap_apply_of_ne_of_ne l q]
  rw [flipOne.there t]
end Frontier

end Xinghan.Plane
