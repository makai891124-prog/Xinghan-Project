import TreeInnerWheel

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


def threeEnds := after leaf (after leaf (after leaf empty))
def closingFan := fork (fanR 3) leaf
def fourChain := List.replicate 3 leaf ++ [stem]

lemma insert_tip (h : p.length = 3) (w : Run (fanR 3) (p ++ [a]) b)
    (t : Run stem [c,d] a) : Run (fanR 4) (p ++ [c,d]) b := by
  have k : Run (fit threeEnds leaf) (p ++ [a] ++ []) b := by
    rw [List.append_nil]
    exact w
  have s := fill_run (P:=threeEnds) h k t
  rw [List.append_nil] at s
  exact s

lemma reverse_pair (k : Run stem [a,b] c) : Run stem [c,b] a ∧
    c ≠ b ∧ -c-b = a := by
  obtain ⟨x,y,s,t,rfl⟩ := stem_run.mp k
  obtain ⟨rfl,n⟩ := List.cons.inj t
  obtain rfl := List.singleton_inj.mp n
  obtain ⟨v,g⟩ := last_turn _ _ s
  exact ⟨stem_run.mpr ⟨_,_,v,rfl,g.symm⟩,v,g⟩

lemma fan_interface (s : InsideOpen closingFan fourChain u a) :
    ∃ t b, Run (fanR 4) (u ++ [t]) b ∧ a ≠ t ∧ -a-t = b := by
  obtain ⟨x,r,i⟩ := s
  obtain ⟨v,w,p,q,rfl,rfl,h,y⟩ := forest_cut i
  obtain ⟨rfl,n⟩ := forest_tips.mp h
  obtain ⟨o,rfl,k⟩ := single_run.mp y
  obtain ⟨c,d,z,rfl,rfl⟩ := stem_run.mp k
  have t : Run stem [c,d] (-c-d) := .join (.tip c) (.tip d) z
  have m := (reverse_pair t).1
  rw [show p ++ [c,d] = p ++ [c] ++ [d] by simp] at r
  generalize fz : p ++ [c] ++ [d] = full at r
  cases r with
  | @join _ _ s e b y j l f =>
    cases l
    have q := card_run j
    have g : deg (fanR 3) = 3 := rfl
    rw [g] at q
    obtain ⟨rfl,e⟩ := List.append_inj fz (by rw [List.length_append,n,List.length_singleton,q])
    obtain rfl := List.singleton_inj.mp e
    obtain ⟨k₁,k₂⟩ := last_turn _ _ f
    exact ⟨_,_,by rw [List.append_assoc]; exact insert_tip n j m,k₁,k₂⟩

end Canopy

end Xinghan.Plane
