import TreePortLaw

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

lemma third_cases : ∀ a b c : Digit, a ≠ b → -a-b ≠ c → c = a ∨ c = b := by decide

lemma three_left (s : SymmetricPorts J) (g : Opens J tripleL) :
    J [0,1,0] 1 ∨ J [1,0,0] 1 := by
  obtain ⟨u,a,t,j⟩ := g
  cases t with
  | @join _ _ p q b c y z n =>
    cases z
    obtain ⟨l,r,m,rfl,rfl⟩ := stem_run.mp y
    rcases third_cases _ _ _ m n with rfl|rfl
    · obtain ⟨σ,f,h,k⟩ := rename_two (c:=0) (d:=1) m (by decide)
      left
      have b := s f j
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,f.gate,h,k] at b
      exact b
    obtain ⟨σ,f,h,k⟩ := rename_two (c:=1) (d:=0) m (by decide)
    right
    have b := s f j
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,f.gate,h,k] at b
    exact b

lemma three_right (s : SymmetricPorts J) (g : Opens J tripleR) :
    J [0,1,0] 1 ∨ J [0,0,1] 1 := by
  obtain ⟨u,a,t,j⟩ := g
  cases t with
  | @join _ _ p q b c y z n =>
    cases y
    obtain ⟨l,r,m,rfl,rfl⟩ := stem_run.mp z
    rcases third_cases _ _ _ m n.symm with rfl|rfl
    · obtain ⟨σ,f,h,k⟩ := rename_two (c:=0) (d:=1) m (by decide)
      right
      have t := s f j
      simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,f.gate,h,k] at t
      exact t
    obtain ⟨σ,f,h,k⟩ := rename_two (c:=1) (d:=0) m (by decide)
    left
    have t := s f j
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,f.gate,h,k] at t
    exact t

def AtLeastTwo (J : List Digit → Digit → Prop) :=
  (J [0,1,0] 1 ∨ J [1,0,0] 1) ∧ (J [0,1,0] 1 ∨ J [0,0,1] 1) ∧
  (J [1,0,0] 1 ∨ J [0,0,1] 1)

theorem two_forms (w : PortLaw 3 J W₀) (l : Opens J tripleL) (r : Opens J tripleR) :
    AtLeastTwo J := by
  have i := three_left w.symm l
  refine ⟨i,three_right w.symm r,?_⟩
  exact i.elim (alternating_exit w) Or.inl

end Canopy

end Xinghan.Plane
