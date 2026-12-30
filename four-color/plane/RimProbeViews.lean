import RimProbeCompass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

def oppositeBits (β : Fin 5 → Bool) := fun i => !(β i)

def sideRead (β : Fin 5 → Bool) := fun i => sideHue i (β i)

def orbitRows (T : Tables V) (p y : Fin 5 → V) (s : Fin 5) (β : Fin 5 → Bool) :=
  edgeMask T (ringShift p s) (ringShift y s) lockB (sideRead (ringShift β s))

lemma orbit_mem :
    f ∈ orbitRows T p y s β ↔ f ∈ T ∧
      (∀ i, f (p (s+i)) = lockB i) ∧ ∀ i, f (y (s+i)) = sideHue i (β (s+i)) := by
  simp only [orbitRows,edgeMask,holdRim,Finset.mem_filter,funext_iff,ringShift,
    comp_apply,sideRead,and_assoc]

structure FiveViews (E : Finset (V × V)) (p y : Fin 5 → V) (T : Tables V) : Prop where
  sealed : ∀ s, SealedDisk E (ringShift p s) T
  close : ∀ a, overEdge E p a (y a)
  proper : ∀ f ∈ T, ∀ a, f (y a) ≠ f (p a) ∧ f (y a) ≠ f (p (a+1))

lemma FiveViews.near (h : FiveViews E p y T) (s i : Fin 5) :
    overEdge E (ringShift p s) i (ringShift y s i) := by
  simpa only [overEdge,ringShift,add_assoc] using h.close (s+i)

theorem FiveViews.opposite (h : FiveViews E p y T) (s : Fin 5) (β : Fin 5 → Bool) :
    (orbitRows T p y s β).card = (orbitRows T p y s (oppositeBits β)).card := by
  have w : flipMask lockB (sideRead (ringShift β s)) = sideRead (ringShift (oppositeBits β) s) :=
    funext fun i => sideHue_flip i _
  unfold orbitRows
  rw [← w]
  exact (h.sealed s).five_exchange.mask_eq (h.near s) _

end Frontier

end Xinghan.Plane
