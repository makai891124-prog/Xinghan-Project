import TreeCaps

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

variable {p' q' x' y' : Hue}

def tracks (T U : Shape) :=
  ∀ ⦃p q x y⦄, p ≠ q → x ≠ y → (x = p ∨ y = q) → meet T U p q x y

lemma row_exit (g : deg T = n) (h : projects T U i₁) :
    ∃ j, 0 < totals T U n i₁ j := by
  obtain ⟨p,q,x,y,a,k,rfl⟩ := h
  exact ⟨_,(tabulate g a).mp k⟩

lemma col_exit (g : deg T = n) (h : projects U T j₁) :
    ∃ i, 0 < totals T U n i j₁ := by
  obtain ⟨p,q,x,y,a,k,rfl⟩ := h
  rw [bar_symm x q]
  exact ⟨_,(tabulate g (apart_rev a)).mp (exchange_meet.mp k)⟩

theorem unique_miss {C : Bool → Bool → ℕ} (r : ∀ i, ∃ j, 0 < C i j)
    (c : ∀ j, ∃ i, 0 < C i j)
    (h : C false false + C true true = C false true + C true false) :
    ∀ i j, C i j = 0 → ∀ k m, C k m = 0 → k = i ∧ m = j := by
  have a : 0 < C false false + C false true := by
    obtain ⟨j,p⟩ := r false
    cases j <;> omega
  have b : 0 < C true false + C true true := by
    obtain ⟨j,p⟩ := r true
    cases j <;> omega
  have d : 0 < C false false + C true false := by
    obtain ⟨i,p⟩ := c false
    cases i <;> omega
  have e : 0 < C false true + C true true := by
    obtain ⟨i,p⟩ := c true
    cases i <;> omega
  intro i j p k m q
  cases i <;> cases j <;> cases k <;> cases m <;> first | exact ⟨rfl,rfl⟩ | omega

theorem make_bits (g : deg T = deg U) (l : tracks T U)
    (r : ∀ i, projects T U i) (c : ∀ j, projects U T j) :
    ∃ I J, secure T U I J := by
  have m := unique_miss (fun i => row_exit rfl (r i))
    (fun j => col_exit rfl (c j)) (totals_law rfl g.symm)
  have a : ∃ i j, ∀ k b, totals T U (deg T) k b = 0 → k = i ∧ b = j := by
    by_cases f : ∃ i j, totals T U (deg T) i j = 0
    · obtain ⟨i,j,d⟩ := f
      exact ⟨i,j,m i j d⟩
    exact ⟨false,false,fun i j d => (f ⟨i,j,d⟩).elim⟩
  obtain ⟨i,j,f⟩ := a
  refine ⟨i = false,j = false,?_⟩
  intro p q x y b e d
  by_cases w : x = p ∨ y = q
  · exact l b e w
  have s : apart p q x y := ⟨b,e,not_or.mp w⟩
  rw [tabulate (n:=deg T) rfl s]
  by_contra h
  obtain ⟨u,v⟩ := f _ _ (Nat.eq_zero_of_not_pos h)
  exact (d.resolve_left (not_or.mp w).1 |>.resolve_left (not_or.mp w).2)
    ⟨by rw [←u,bar_zero],by rw [←v,bar_zero]⟩

end Canopy

end Xinghan.Plane
