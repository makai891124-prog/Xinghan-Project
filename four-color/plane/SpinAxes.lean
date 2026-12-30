import SpinRatio

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}


variable {E : Finset (V × V)}

/-- A shear of the colour square, or an unconditional bit switch. -/
def shear (b : Bool) (P : Bool → Prop) (u : Hue) :=
  if P (lane b u) then invert b u else u

lemma shear_keep (b : Bool) (P : Bool → Prop) (u : Hue) :
    lane b (shear b P u) = lane b u := by
  by_cases h : P (lane b u)
  · rw [shear,ite_eq_left h,lane_invert]
  · rw [shear,ite_eq_right h]

lemma shear_inv (b : Bool) (P : Bool → Prop) (u : Hue) :
    shear b P (shear b P u) = u := by
  rw [shear,shear_keep]
  by_cases h : P (lane b u)
  · rw [ite_eq_left h,shear,ite_eq_left h,invert_twice]
  · rw [ite_eq_right h,shear,ite_eq_right h]

lemma shear_rows (m : Flexible E T) (b : Bool) (P : Bool → Prop) (t : f ∈ T) :
    (shear b P ∘ f) ∈ T := by
  have h : whole (sameChain E (lane b ∘ f)) (fun v => P (lane b (f v))) := by
    intro i j e a
    exact (congrArg P (chain_value e)).mp a
  exact m b f t _ h

lemma shear_sum (m : Flexible E T) (b : Bool) (P : Bool → Prop) (v : (V → Hue) → ℕ) :
    (∑ f ∈ T, v (shear b P ∘ f)) = ∑ f ∈ T, v f :=
  stable_set T (fun f => shear b P ∘ f)
    (fun f => funext fun x => shear_inv b P (f x)) (fun _ h => shear_rows m b P h) v

def shearX := shear true (· = true)
def shearY := shear false (· = true)

lemma three_axes (u v : Hue) :
    tally (u.1 = v.1) + tally ((shearX u).1 = (shearX v).1) +
    tally ((shearX (shearY u)).1 = (shearX (shearY v)).1) = 1 + 2 * tally (u = v) := by
  obtain ⟨p,q⟩ := u
  obtain ⟨r,s⟩ := v
  cases p <;> cases q <;> cases r <;> cases s <;>
    simp [tally,shearX,shearY,shear,lane,invert]

def coinc (T : Tables V) (a b : V) := ∑ f ∈ T, tally (f a = f b)
def sameBit (T : Tables V) (a b : V) := ∑ f ∈ T, tally ((f a).1 = (f b).1)

theorem three_equal (m : Flexible E T) (a b : V) :
    3 * sameBit T a b = T.card + 2 * coinc T a b := by
  have x : (∑ f ∈ T, tally ((shearX (f a)).1 = (shearX (f b)).1)) = sameBit T a b :=
    shear_sum m true (· = true) (fun g => tally ((g a).1 = (g b).1))
  have y : (∑ f ∈ T, tally ((shearX (shearY (f a))).1 = (shearX (shearY (f b))).1)) =
      sameBit T a b :=
    (shear_sum m false (· = true) (fun g => tally ((shearX (g a)).1 = (shearX (g b)).1))).trans x
  have h := Finset.sum_congr (s₁:=T) rfl (fun f _ => three_axes (f a) (f b))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,x,y,Finset.sum_const,smul_eq_mul,mul_one] at h
  unfold sameBit coinc at *
  omega

end Spin

end Xinghan.Plane
