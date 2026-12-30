import TreeWheelMeet

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}


abbrev Place5 := Fin 5 → Digit

def tag5 (i j : Fin 5) (t : Fin 5) : Digit := if t = i then 2 else if t = j then 1 else 0

def firstFour (g : Place5) : List Digit := [g 0,g 1,g 2,g 3]

def register5 {α : Type} (H : List Digit → Digit → α) (i j : Fin 5) : α :=
  H (firstFour (tag5 i j)) (tag5 i j 4)

def adjacent5 (J : List Digit → Digit → Prop) (i : Fin 5) :=
  register5 J i (nxt i)

def diagonal5 (J : List Digit → Digit → Prop) (i : Fin 5) :=
  register5 J (nxt i) (nxt (nxt (nxt (nxt i))))

lemma tag_swap (i j t : Fin 5) (v : i ≠ j) :
    -tag5 i j t + 0 = tag5 j i t := by
  unfold tag5
  by_cases h : t = i
  · subst t
    rw [ite_eq_left rfl,ite_eq_right v,ite_eq_left rfl]
    rfl
  by_cases a : t = j
  · rw [ite_eq_right h,ite_eq_left a,ite_eq_left a]
    rfl
  rw [ite_eq_right h,ite_eq_right a,ite_eq_right a,ite_eq_right h]
  rfl

lemma register_swap (s : SymmetricPorts J) (i j : Fin 5) :
    register5 J i j → register5 J j i := by
  intro v
  by_cases h : i = j
  · subst j; exact v
  have a := s (flip_rename 0) v
  simp only [register5,firstFour,List.map_cons,List.map_nil,tag_swap i j _ h] at a ⊢
  exact a

lemma register_symm (s : SymmetricPorts J) (i j : Fin 5) :
    register5 J i j ↔ register5 J j i :=
  ⟨register_swap s i j,register_swap s j i⟩

lemma register_nn (s : PortLaw 4 J W₀) (i j : Fin 5) :
    0 ≤ register5 W₀ i j := s.nonneg _ _

lemma register_pos (s : PortLaw 4 J W₀) (i j : Fin 5) :
    0 < register5 W₀ i j ↔ register5 J i j := s.support _ _

end Canopy

end Xinghan.Plane
