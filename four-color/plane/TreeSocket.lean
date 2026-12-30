import TreeFloor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

/-- A tree with one distinguished place where a whole subtree may be fitted. -/
inductive Socket where
  | empty
  | before (p : Socket) (r : Shape)
  | after (l : Shape) (p : Socket)

open Socket

def fit : Socket → Shape → Shape
  | empty, T => T
  | before p r,T => fork (fit p T) r
  | after l p,T => fork l (fit p T)

def earlier : Socket → ℕ
  | empty => 0
  | before p _ => earlier p
  | after l p => deg l + 1 + earlier p

variable {P Q : Socket}

lemma fit_deg (P : Socket) (T : Shape) : deg (fit P T) = deg (fit P leaf) + deg T := by
  induction P with
  | empty => simp [fit,deg]
  | before p r i => simp only [fit,deg,i]; omega
  | after l p i => simp only [fit,deg,i]; omega

lemma earlier_le (P : Socket) : earlier P ≤ deg (fit P leaf) := by
  induction P with
  | empty => exact le_rfl
  | before p r i => rw [earlier,fit,deg]; omega
  | after l p i => rw [earlier,fit,deg]; omega

def frontUp : List ℕ → List ℕ
  | [] => []
  | i :: t => (i+1) :: t

lemma up_append (e : s ≠ []) (t : List ℕ) :
    frontUp (s ++ t) = frontUp s ++ t := by
  cases s with
  | nil => contradiction
  | cons a u => rfl

lemma up_length (s : List ℕ) : (frontUp s).length = s.length := by cases s <;> rfl

lemma up_print (T : Shape) (i : ℕ) : printAt T (i+1) = frontUp (printAt T i) := by
  induction T generalizing i with
  | leaf => rfl
  | fork l r il _ =>
    rw [printAt,printAt,il,up_append]
    intro h
    have e := congrArg List.length h
    rw [print_length,List.length_nil] at e
    omega

lemma expose (T : Shape) (d : k ≤ deg T) :
    ∃ P A s t, fit P A = T ∧ earlier P = k ∧ s.length = k ∧
      ∀ B, digits (fit P B) = s ++ digits B ++ t := by
  induction T generalizing k with
  | leaf =>
    rw [deg] at d
    obtain rfl : k = 0 := by omega
    exact ⟨empty,leaf,[],[],rfl,rfl,rfl,by simp [fit]⟩
  | fork l r il ir =>
    by_cases v : k = 0
    · subst k
      exact ⟨empty,fork l r,[],[],rfl,rfl,rfl,by simp [fit]⟩
    by_cases u : k ≤ deg l
    · obtain ⟨P,A,s,t,e,y,j,w⟩ := il u
      have m : s ≠ [] := by intro i; subst s; simp at j; omega
      refine ⟨before P r,A,frontUp s,t ++ digits r,by rw [fit,e],y,(up_length s).trans j,?_⟩
      intro B
      change printAt (fit P B) (0+1) ++ digits r = _
      rw [up_print,show printAt _ 0 = _ from w B,List.append_assoc,up_append m]
      simp only [List.append_assoc]
    rw [deg] at d
    obtain ⟨P,A,s,t,e,y,j,w⟩ := ir (k:=k-(deg l+1)) (by omega)
    refine ⟨after l P,A,printAt l 1 ++ s,t,by rw [fit,e],by rw [earlier,y]; omega,
      by rw [List.length_append,print_length,j]; omega,?_⟩
    intro B
    change printAt l 1 ++ digits (fit P B) = _
    rw [w]
    simp only [List.append_assoc]

end Canopy

end Xinghan.Plane
