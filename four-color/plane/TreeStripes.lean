import TreeSwitch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

variable {d h : Fin n → Bool} {k : ℕ → Bool} {i₁ j₁ : Bool}

def census (T U : Shape) (d : Fin n → Bool) (i j : Bool) : ℕ :=
  ∑ h : Fin n → Bool, if twin T U d h i j then 1 else 0

def totals (T U : Shape) (n : ℕ) (i j : Bool) : ℕ :=
  ∑ d : Fin n → Bool, census T U d i j

theorem stripe (g : deg T = n) (a : deg U = n) (d : Fin n → Bool) :
    (∀ i, census T U d i false = census T U d i true) ∨
    (∀ j, census T U d false j = census T U d true j) := by
  obtain ⟨m,t,f⟩ := fixed_switch g a d
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨(over · m),(over · m),
    fun h => over_over h m,fun h => over_over h m⟩
  have r (i j : Bool) : census T U d i j = census T U d (i ^^ t) (j ^^ (!t)) := by
    unfold census
    refine Fintype.sum_equiv e _ _ (fun h => ?_)
    change _ = if twin T U d (over h m) _ _ then (1 : ℕ) else 0
    simp only [f]
  cases t
  · exact .inl (fun i => by simpa using r i false)
  exact .inr (fun j => by simpa using r false j)

theorem stripe_law (g : deg T = n) (a : deg U = n) (d : Fin n → Bool) :
    census T U d false false + census T U d true true =
    census T U d false true + census T U d true false := by
  rcases stripe g a d with r|r
  · rw [r false,r true]
  rw [r false,r true,add_comm]

theorem weighted_law (g : deg T = n) (a : deg U = n) (w : (Fin n → Bool) → ℕ) :
    (∑ d, w d * census T U d false false) + (∑ d, w d * census T U d true true) =
    (∑ d, w d * census T U d false true) + (∑ d, w d * census T U d true false) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [←mul_add,←mul_add,stripe_law g a]

theorem totals_law (g : deg T = n) (a : deg U = n) :
    totals T U n false false + totals T U n true true =
    totals T U n false true + totals T U n true false := by
  simpa only [one_mul,totals] using weighted_law g a (fun _ => 1)

end Canopy

end Xinghan.Plane
