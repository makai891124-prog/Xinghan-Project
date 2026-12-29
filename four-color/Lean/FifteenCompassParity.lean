import FifteenCompassComplete

/-!
三个询问位置的全部闭曲线只保留一位。每一位各有四种完整解，八种解都由同一张网给出。
-/
namespace Xinghan.Marked.Compass

open Exchange

variable {w v : Nat → Nat → Bool}

def odd (t : Triple) : Bool := t.1 ^^ t.2.1 ^^ t.2.2

theorem fundamental (q : Alt w) :
    turn w 0 1 2 = odd (triple w) := by
  rw [turn,q.symm 2 0,triple,odd]
  simp only [Bool.xor_left_comm,Bool.xor_comm]

theorem one_bit (q : Alt w) (p : Alt v) :
    SameTours threeSeats w v ↔ odd (triple w) = odd (triple v) := by
  have r : 0 ∈ threeSeats := by decide
  rw [all_iff q p r,← fundamental q,← fundamental p]
  constructor
  · exact fun h => h 1 (by decide) 2 (by decide)
  intro h
  have z : turn w 0 2 1 = turn v 0 2 1 :=
    ((turn_alt q 0).symm 2 1).trans (h.trans ((turn_alt p 0).symm 1 2))
  have c (i : Nat) : turn w 0 i 0 = false :=
    ((turn_alt q 0).symm i 0).trans (center_zero q 0 i)
  have d (i : Nat) : turn v 0 i 0 = false :=
    ((turn_alt p 0).symm i 0).trans (center_zero p 0 i)
  simp [threeSeats,h,z,c,d,center_zero q,center_zero p,
    (turn_alt q 0).diag,(turn_alt p 0).diag]

theorem loop_data (t u : Triple) :
    SameTours threeSeats (selected (realize t)) (selected (realize u)) ↔
      odd t = odd u := by
  rw [one_bit (select_alt _) (select_alt _),select_all,select_all]

end Xinghan.Marked.Compass
