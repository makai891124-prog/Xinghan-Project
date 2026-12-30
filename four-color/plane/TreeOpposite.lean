import TreeTrace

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

theorem marks_conflict (t : Layout T 0 (places n) (n+2) E) (u : Layout U 1 (places n) (n+3) F)
    (s : 0 < n) (b : corners D n) (M : ℕ → Prop) (c : complete (E ++ F) (stays D M))
    (p : ¬ M 1) (q : ¬ M (n+3)) (x : M 0) (y : M (n+2)) : False := by
  have z : places n ≠ [] := by
    intro e
    have h := congrArg List.length e
    rw [places,List.length_ofFn,List.length_nil] at h
    omega
  obtain ⟨i,j,k,l⟩ := b
  have h := fee_balance t u c z (by rw [i,j]; decide) (by rw [k,l]; decide) p q
  simp [fee,level,x,y,i,k] at h

lemma two_paints (a b : ℕ → Bool) (r : respects E (fun i => (D i,a i)))
    (s : respects E (fun i => (D i,b i))) : complete E (stays D (fun i => a i ≠ b i)) := by
  have equal : ∀ i j k l : Bool, i ≠ j → k ≠ l → (i ≠ k ↔ j ≠ l) := by decide
  intro e h k
  exact equal _ _ _ _ (fun t => r e h (Prod.ext k t)) (fun t => s e h (Prod.ext k t))

lemma check_bits (t : Layout T 0 (places n) (n+2) E) (u : Layout U 1 (places n) (n+3) F)
    (a : twin T U d h i₁ j₁) : respects (E ++ F) (fun i => (areas d i,signsAt h i₁ j₁ i)) := by
  obtain ⟨x,p,y,q⟩ := at_four h i₁ false j₁ false
  apply (twin_layout t u d (signsAt h i₁ j₁) p q).mp
  rw [signs_low,signsAt,x,y]
  exact a

theorem no_opposite (g : deg T = n) (a : deg U = n) (s : 0 < n)
    {h' : Fin n → Bool} {i₂ j₂ : Bool}
    (b : twin T U d h i₁ j₁) (c : twin T U d h' i₂ j₂) : i₁ = i₂ ∨ j₁ = j₂ := by
  obtain ⟨_,t⟩ := draw T 0 (n+2) (S:=places n) (by rw [places,List.length_ofFn,g])
  obtain ⟨_,u⟩ := draw U 1 (n+3) (S:=places n) (by rw [places,List.length_ofFn,a])
  have m := two_paints _ _ (check_bits t u b) (check_bits t u c)
  have l : corners (areas d) n := at_four _ _ _ _ _
  obtain ⟨x,p,y,q⟩ := at_four h i₁ false j₁ false
  obtain ⟨X,P,Y,Q⟩ := at_four h' i₂ false j₂ false
  by_contra w
  obtain ⟨i,j⟩ := not_or.mp w
  exact marks_conflict t u s l _ m (by simp [signsAt,p,P]) (by simp [signsAt,q,Q])
    (by simp [signsAt,x,X,i]) (by simp [signsAt,y,Y,j])

theorem census_opposite (g : deg T = n) (a : deg U = n) (s : 0 < n) (d : Fin n → Bool)
    (i j : Bool) : census T U d i j = 0 ∨ census T U d (!i) (!j) = 0 := by
  have one (x y) : 0 < census T U d x y ↔ ∃ h, twin T U d h x y := by
    rw [census,positive_iff]
    apply exists_congr
    intro h
    split <;> simp_all
  by_contra k
  obtain ⟨p,q⟩ := not_or.mp k
  obtain ⟨_,e⟩ := (one _ _).mp (Nat.pos_of_ne_zero p)
  obtain ⟨_,f⟩ := (one _ _).mp (Nat.pos_of_ne_zero q)
  have u := no_opposite g a s e f
  cases i <;> cases j <;> simp at u

end Canopy

end Xinghan.Plane
