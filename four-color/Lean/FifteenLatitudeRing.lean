import FifteenMeetingSurgery
import FourteenOriginTurnSum

/-!
每条纬线上按模 n 循环编号。上层第 i 列的点只接到下层相同一列与前一列。distance 按向前数的步数定义。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

def successor (i : Fin n) : Fin n :=
  ⟨if i.val+1<n then i.val+1 else 0,by split <;> omega⟩

def previous (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1,by split <;> omega⟩

theorem next_prev (i : Fin n) : successor (previous i) = i := by
  apply Fin.ext
  simp only [successor,previous]
  repeat' split
  all_goals omega

theorem prev_next (i : Fin n) : previous (successor i) = i := by
  apply Fin.ext
  simp only [successor,previous]
  repeat' split
  all_goals omega

theorem inject (e : successor i = successor j) : i=j := by
  simpa only [prev_next] using congrArg previous e

theorem moves (h : 2≤n) (i : Fin n) : successor i ≠ i := by
  intro e
  have z := congrArg Fin.val e
  simp only [successor] at z
  split at z <;> omega

theorem moves_back (h : 2≤n) (i : Fin n) : previous i ≠ i := by
  intro e
  have z := next_prev i
  rw [e] at z
  exact moves h i z

def distance (x i : Fin n) := if x.val ≤ i.val then i.val-x.val else n+i.val-x.val

theorem old (e : x=successor i) : distance x i = n-1 := by
  subst x
  simp only [distance,successor]
  repeat' split
  all_goals omega

theorem young (h : 2≤n) (x : Fin n) : distance x (successor x) = 1 := by
  simp only [distance,successor]
  repeat' split
  all_goals omega

theorem farther (z : successor i ≠ x) : distance x (successor i) = distance x i + 1 := by
  have d : (successor i).val ≠ x.val := fun e => z (Fin.ext e)
  simp only [distance,successor] at d ⊢
  repeat' split
  all_goals split at d <;> omega

def slope (i j : Fin n) := i=j ∨ i=successor j

theorem next_slope (i j : Fin n) : slope i j ↔ j=i ∨ j=previous i := by
  constructor
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr (prev_next _).symm
  rintro (rfl|rfl)
  · exact .inl rfl
  · exact .inr (next_prev _).symm

end Xinghan.Marked.Latitude
