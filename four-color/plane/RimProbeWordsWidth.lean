import RimProbeTripleCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}

def cleanLoop : List Hue → Prop
  | [] => False
  | a :: l => List.IsChain (· ≠ ·) (a :: (l ++ [a]))

def wideEnough (n : ℕ) (A : Finset Hue) : Prop :=
  2 ≤ A.card ∧ (3 ≤ n → 3 ≤ A.card) ∧ (5 ≤ n → 4 ≤ A.card)

def wideWord (n : ℕ) (u : List Hue) :=
  u.length = n ∧ cleanLoop u ∧ wideEnough n u.toFinset

lemma wideEnough.add {A : Finset Hue} (h : wideEnough n A)
    (p : a ∈ A) (q : b ∈ A) :
    ∃ c, a ≠ c ∧ c ≠ b ∧ wideEnough (n+1) (insert c A) ∧
      wideEnough (n+2) (insert c A) := by
  unfold wideEnough at *
  by_cases w : 4 ≤ A.card
  · obtain ⟨c,s,t⟩ : ∃ c, a ≠ c ∧ c ≠ b := by
      by_cases x : a = q0 ∨ b = q0
      · by_cases y : a = q1 ∨ b = q1
        · exact ⟨q2,by unfold q0 q1 q2 at *; grind,by unfold q0 q1 q2 at *; grind⟩
        exact ⟨q1,(not_or.mp y).1,Ne.symm (not_or.mp y).2⟩
      exact ⟨q0,(not_or.mp x).1,Ne.symm (not_or.mp x).2⟩
    have r : A.card ≤ (insert c A).card := Finset.card_le_card (Finset.subset_insert _ _)
    exact ⟨c,s,t,by omega,by omega⟩
  obtain ⟨c,y⟩ : ∃ c, c ∉ A := by
    by_contra! m
    have v : (Finset.univ : Finset Hue) ⊆ A := fun i _ => m i
    have u := Finset.card_le_card v
    rw [show (Finset.univ : Finset Hue).card = 4 by decide] at u
    omega
  have s := Finset.card_insert_of_notMem y
  exact ⟨c,fun e => y (e ▸ p),fun e => y (e ▸ q),by omega,by omega⟩

lemma wideWord.rotate (h : wideWord n (a :: b :: u)) :
    wideWord n (b :: (u ++ [a])) := by
  obtain ⟨e,t,w⟩ := h
  refine ⟨by simpa using e,?_,?_⟩
  · have d := List.isChain_cons_cons.mp t
    change List.IsChain (· ≠ ·) ((b :: (u ++ [a])) ++ [b])
    rw [List.cons_append,List.append_assoc]
    exact (List.isChain_append_cons_cons (l₁ := b :: u) (b:=a) (c:=b) (l₂:=[])).mpr ⟨d.2,d.1,by simp⟩
  simpa [Finset.insert_comm] using w

end Frontier

end Xinghan.Plane
