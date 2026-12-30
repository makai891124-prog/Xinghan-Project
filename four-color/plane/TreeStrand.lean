import TreeOpposite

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

def strand (A B C D w : ℕ) :=
  (A = w ∧ B = w ∧ C = 0 ∧ D = 0) ∨ (A = 0 ∧ B = 0 ∧ C = w ∧ D = w) ∨
  (A = w ∧ B = 0 ∧ C = w ∧ D = 0) ∨ (A = 0 ∧ B = w ∧ C = 0 ∧ D = w)

theorem one_strand (g : deg T = n) (a : deg U = n) (s : 0 < n) (d : Fin n → Bool) :
    ∃ w, strand (census T U d false false) (census T U d false true)
      (census T U d true false) (census T U d true true) w := by
  have k : census T U d false false = 0 ∨ census T U d true true = 0 :=
    census_opposite g a s d false false
  rcases stripe g a d with r|r
  · rcases k with h|h
    · exact ⟨_,.inr (.inl ⟨h,(r false).symm.trans h,r true,rfl⟩)⟩
    exact ⟨_,.inl ⟨r false,rfl,(r true).trans h,h⟩⟩
  rcases k with h|h
  · exact ⟨_,.inr (.inr (.inr ⟨h,r true,(r false).symm.trans h,rfl⟩))⟩
  exact ⟨_,.inr (.inr (.inl ⟨r false,(r true).trans h,rfl,h⟩))⟩

theorem strand_square {A B C D w : ℕ} (h : strand A B C D w) :
    (A + B + C + D)^2 = 2 * (A^2 + B^2 + C^2 + D^2) := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [pow_two,zero_mul,add_zero,zero_add,mul_add,add_mul,two_mul]

def supported (T U : Shape) (n : ℕ) (i j : Bool) :=
  ∃ d h : Fin n → Bool, twin T U d h i j

/-- The support of the sum is the union of the supported rows and columns.
    No subtraction or comparison of large counts is needed. -/
theorem supported_by_neighbor (g : deg T = n) (a : deg U = n)
    (e : supported T U n i₁ j₁) :
    supported T U n (!i₁) j₁ ∨ supported T U n i₁ (!j₁) := by
  obtain ⟨d,h,k⟩ := e
  obtain ⟨v,t,r⟩ := fixed_switch g a d
  have m := (r h i₁ j₁).mpr k
  cases t
  · right
    exact ⟨_,_,by simpa using m⟩
  left
  exact ⟨_,_,by simpa using m⟩

end Canopy

end Xinghan.Plane
