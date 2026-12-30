import TreeSocket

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

lemma locate (h : digits T = s ++ digits A ++ t) :
    ∃ P, fit P A = T ∧ earlier P = s.length ∧ ∀ B, digits (fit P B) = s ++ digits B ++ t := by
  have v := congrArg List.length h
  simp only [digits,print_length,List.length_append] at v
  obtain ⟨P,B,w,u,d,l,g,c⟩ := expose T (k:=s.length) (by omega)
  have y := c B
  rw [d,h,List.append_assoc,List.append_assoc] at y
  obtain ⟨rfl,e⟩ := List.append_inj y g.symm
  obtain ⟨rfl,rfl⟩ := print_prefix A B 0 e
  exact ⟨P,d,l,c⟩

/-- The very same exterior works for every replacement with the same
    output digit, even when the length of the replacement changes. -/
theorem unplug (P : Socket) (g : Run (fit P A) x a) :
    ∃ p w q d, p.length = earlier P ∧ x = p ++ w ++ q ∧ Run A w d ∧
      ∀ (B : Shape) (z : List Digit), Run B z d → Run (fit P B) (p ++ z ++ q) a := by
  induction P generalizing x a with
  | empty =>
    exact ⟨[],x,[],a,rfl,by simp,g,fun _ _ k => by simpa [fit] using k⟩
  | before P r ih =>
    cases g with
    | @join _ _ u v i j y z n =>
      obtain ⟨p,w,q,d,h,e,t,f⟩ := ih y
      refine ⟨p,w,q ++ v,d,h,by rw [e,List.append_assoc (p++w)],t,?_⟩
      intro B c m
      rw [←List.append_assoc (p++c)]
      exact Run.join (f B c m) z n
  | after l P ih =>
    cases g with
    | @join _ _ u v i j y z n =>
      obtain ⟨p,w,q,d,h,e,t,f⟩ := ih z
      refine ⟨u ++ p,w,q,d,by rw [List.length_append,h,card_run y,earlier],?_,t,?_⟩
      · rw [e]
        simp only [List.append_assoc]
      intro B c m
      simpa only [fit,List.append_assoc] using Run.join y (f B c m) n

lemma compare_parts {p v w : List Digit} (d : x ++ y ++ z = p ++ v ++ w)
    (i : x.length = p.length) (j : y.length = v.length) : x = p ∧ y = v ∧ z = w := by
  rw [List.append_assoc,List.append_assoc] at d
  obtain ⟨a,b⟩ := List.append_inj d i
  exact ⟨a,List.append_inj b j⟩

theorem fill_run (s : x.length = earlier P) (g : Run (fit P leaf) (x ++ [b] ++ y) a)
    (h : Run T z b) : Run (fit P T) (x ++ z ++ y) a := by
  obtain ⟨p,w,q,d,j,t,k,v⟩ := unplug P g
  cases k
  obtain ⟨rfl,e,rfl⟩ := compare_parts t (s.trans j.symm) rfl
  obtain rfl := List.singleton_inj.mp e
  exact v _ _ h

end Canopy

end Xinghan.Plane
