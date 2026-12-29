import FifteenOriginEdges

/-!
只记每次移动和所到地点。每个重复地点的累计位移相等，当且仅当有一份共同坐标解释这条记录。终点回原位单独不够。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {n : Nat} {a : Nat → S} {u v : Nat → Int} {x y : S → Int}

def Fits (a : Nat → S) (u : Nat → Int) (n : Nat) (x : S → Int) :=
  ∀ i, i<n → x (a (i+1)) - x (a i) = u i

def Agrees (a : Nat → S) (u : Nat → Int) (n : Nat) :=
  ∀ i, i≤n → ∀ j, j≤n → a i = a j → plusInt i u = plusInt j u

theorem displace (h : Fits a u n x) (i : Nat) (s : i≤n) :
    plusInt i u = x (a i) - x (a 0) := by
  induction i with
  | zero => simp [plusInt]
  | succ k ih => rw [plusInt,← h k s,ih (by omega)]; omega

theorem potential (h : Agrees a u n) :
    ∃ x : S → Int, ∀ i, i≤n → x (a i) = plusInt i u := by
  classical
  let seen := fun z => ∃ k, k≤n ∧ a k=z
  let rep (z : S) := if b : seen z then Classical.choose b else 0
  refine ⟨fun z => plusInt (rep z) u,?_⟩
  intro i s
  have b : seen (a i) := ⟨i,s,rfl⟩
  have z := Classical.choose_spec b
  simp only [rep,dite_eq_left b]
  exact h _ z.1 i s z.2

theorem reconstruct : (∃ x, Fits a u n x) ↔ Agrees a u n := by
  constructor
  · rintro ⟨x,h⟩ i s j t e
    rw [displace h i s,displace h j t,e]
  intro h
  obtain ⟨x,q⟩ := potential h
  exact ⟨x,fun i m => by rw [q _ m,q _ (by omega),plusInt]; omega⟩

theorem unique_offset (h : Fits a u n x) (k : Fits a u n y) :
    ∀ i, i≤n → x (a i) - y (a i) = x (a 0) - y (a 0) := by
  intro i s
  have m := (displace h i s).symm.trans (displace k i s)
  omega

theorem closes (h : Agrees a u n) (z : a n=a 0) : plusInt n u = 0 :=
  h n (by omega) 0 (by omega) z

def back (i : Nat) := decide (i%2=1)
def wrong (i : Nat) : Int := if i<2 then 1 else -1

theorem closed_bad :
    back 4 = back 0 ∧ plusInt 4 wrong = 0 ∧ ¬ ∃ x, Fits back wrong 4 x := by
  rw [reconstruct]
  refine ⟨rfl,rfl,fun h => ?_⟩
  exact (by decide : plusInt 2 wrong ≠ plusInt 0 wrong)
    (h 2 (by decide) 0 (by decide) rfl)

end Xinghan.Marked.Moving
