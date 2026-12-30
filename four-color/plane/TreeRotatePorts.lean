import TreeReroot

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


def AllCaps (n : ℕ) (J : List Digit → Digit → Prop) :=
  ∀ H, deg H + 1 = n → Opens J H

def shiftPorts (J : List Digit → Digit → Prop) (u : List Digit) (a : Digit) :=
  ∃ v b, u = v ++ [b] ∧ J (a :: v) b

lemma shift_caps (s : AllCaps n J) : AllCaps n (shiftPorts J) := by
  intro H d
  obtain ⟨x,a,t,k⟩ := s (rebase H) (by rw [rebase_deg,d])
  obtain ⟨b,y,rfl,h⟩ := rebase_run t
  exact ⟨_,_,h,y,a,rfl,k⟩

lemma shift_symm (s : SymmetricPorts J) : SymmetricPorts (shiftPorts J) := by
  rintro σ u a h ⟨v,b,rfl,k⟩
  exact ⟨v.map σ,σ b,by rw [List.map_append,List.map_singleton],s h k⟩

lemma shift_four (J : List Digit → Digit → Prop) (a b c d t : Digit) :
    shiftPorts J [a,b,c,d] t ↔ J [t,a,b,c] d := by
  constructor
  · rintro ⟨v,g,h,j⟩
    change [a,b,c] ++ [d] = v ++ [g] at h
    have k := congrArg List.length h
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at k
    obtain ⟨rfl,e⟩ := List.append_inj h (Nat.add_right_cancel k)
    obtain rfl := List.singleton_inj.mp e
    exact j
  exact fun k => ⟨[a,b,c],d,rfl,k⟩

lemma next_tag (x y i : Fin 5) : tag5 (nxt x) (nxt y) (nxt i) = tag5 x y i := by
  simp only [tag5,nxt,add_left_inj]

lemma shift_register (J : List Digit → Digit → Prop) (x y : Fin 5) :
    register5 (shiftPorts J) x y ↔ register5 J (nxt x) (nxt y) := by
  rw [register5,firstFour,shift_four]
  change _ ↔ J [tag5 (nxt x) (nxt y) (nxt 4),tag5 (nxt x) (nxt y) (nxt 0),
    tag5 (nxt x) (nxt y) (nxt 1),tag5 (nxt x) (nxt y) (nxt 2)] (tag5 (nxt x) (nxt y) (nxt 3))
  simp only [next_tag]

end Canopy

end Xinghan.Plane
