import RimProbeAlternate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
open Spin
variable {V I : Type} [LinearOrder I] {i j k l : I}
variable {u : I → V} {E : Finset (V × V)} {T : Tables V}
variable {p : V → Bool} {w : I → Bool} {f : V → Hue}


def parity (y : Hue) : ℤ := if y.2 then -1 else 1

lemma parity_flip (y : Hue) : parity (invert false y) = -parity y := by
  rcases y with ⟨_,_|_⟩ <;> rfl

def product4 (i j k l : I) (y : I → Hue) : ℤ :=
  parity (y i) * parity (y j) * parity (y k) * parity (y l)

def observe (i j k l : I) (w : I → Bool) (y : I → Hue) : ℤ :=
  if firstMap y = w then product4 i j k l y else 0

theorem opposite (z : diskOrderOn E u) (d : i < j) (e : j < k) (g : k < l)
    (h : alt w i j k l) (f : V → Hue) :
    observe i j k l w ((act E u i j k f) ∘ u) = -observe i j k l w (f ∘ u) := by
  have b : firstMap (act E u i j k f ∘ u) = firstMap (f ∘ u) :=
    congrArg (· ∘ u) (act_first E u i j k f)
  rw [observe,observe,b]
  split
  next t =>
    have r : alt (firstMap f ∘ u) i j k l := by
      change alt (firstMap (f ∘ u)) _ _ _ _
      rw [t]
      exact h
    rcases swap_one z d e g r with ⟨a,b,c,y⟩|⟨a,b,c,y⟩ <;>
      simp only [product4,comp_apply,act,untilAt,a,b,c,y,ite_true,ite_false,parity_flip] <;>
      ring
  exact neg_zero.symm

/-- Other boundary positions stay in the conditioning event. -/
theorem moment_zero (z : diskOrderOn E u) (m : Flexible E T)
    (d : i < j) (e : j < k) (g : k < l) (h : alt w i j k l) :
    ∑ f ∈ T, observe i j k l w (f ∘ u) = 0 := by
  have t (f) (a : f ∈ T) : act E u i j k f ∈ T :=
    m false f a _ (swap_whole E u i j k (firstMap f))
  have a : (∑ f ∈ T, observe i j k l w (f ∘ u)) =
      ∑ f ∈ T, -observe i j k l w (f ∘ u) := by
    symm
    apply Finset.sum_nbij' _ _ t t (fun _ _ => cancel_act _ _ _ _ _ _)
      (fun _ _ => cancel_act _ _ _ _ _ _)
    intro f _
    exact (opposite z d e g h f).symm
  rw [Finset.sum_neg_distrib] at a
  omega

end Frontier

end Xinghan.Plane
