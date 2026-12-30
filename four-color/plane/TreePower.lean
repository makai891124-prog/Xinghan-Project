import TreeHalve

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

lemma over_sheet (h a b : Fin n → Bool) (i j : Bool) :
    signsAt (over h (over a b)) i j =
    over (signsAt h i j) (over (signsAt a i j) (signsAt b i j)) := by
  funext v
  simp only [signsAt,over,sheet]
  split_ifs <;> simp

lemma triple_bits {a b c : ℕ → Bool}
    (r : respects E (fun i => (D i,a i))) (s : respects E (fun i => (D i,b i)))
    (t : respects E (fun i => (D i,c i))) :
    respects E (fun i => (D i,over c (over a b) i)) := by
  have f := two_paints _ _ r s
  have e (i j : Bool) (d : Decidable (i ≠ j)) : @decide (i ≠ j) d = (i ^^ j) := by
    cases d with
    | isFalse h =>
      have w := Classical.byContradiction h
      subst j
      cases i <;> rfl
    | isTrue h => cases i <;> cases j <;> first | rfl | exact (h rfl).elim
  have u := (signs_toggle _ f c).mpr t
  simp only [e] at u
  exact u

lemma triple_twin (g : deg T = n) (a : deg U = n)
    {u v : Fin n → Bool} (i j : Bool) (s : twin T U d u i j)
    (t : twin T U d v i j) (r : twin T U d h i j) :
    twin T U d (over h (over u v)) i j := by
  obtain ⟨_,p⟩ := draw T 0 (n+2) (S:=places n) (by rw [places,List.length_ofFn,g])
  obtain ⟨_,q⟩ := draw U 1 (n+3) (S:=places n) (by rw [places,List.length_ofFn,a])
  have b := triple_bits (check_bits p q s) (check_bits p q t) (check_bits p q r)
  rw [← over_sheet] at b
  obtain ⟨x,P,y,Q⟩ := at_four (over h (over u v)) i false j false
  have l := (twin_layout p q d (signsAt _ i j) P Q).mpr b
  rw [signs_low,signsAt,x,y] at l
  exact l

theorem cell_power (g : deg T = n) (a : deg U = n)
    (k : 0 < census T U d i₁ j₁) : ∃ j : ℕ, census T U d i₁ j₁ = 2^j := by
  rw [census,← Finset.card_filter] at k ⊢
  refine closed_power ?_ k
  intro u x v y w z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at x y z ⊢
  exact triple_twin g a _ _ x y z

end Canopy

end Xinghan.Plane
