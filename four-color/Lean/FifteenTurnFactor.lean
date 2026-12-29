import FifteenTurnBoard

/-!
乘六后余数为零的取值，是模数除以最大公因数后的步长的整倍数。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def pieces (d : Nat) := d.gcd 6
def pace (d : Nat) := d/pieces d

theorem divide (d : Nat) : pieces d ∣ d := Nat.gcd_dvd_left _ _
theorem six (d : Nat) : pieces d ∣ 6 := Nat.gcd_dvd_right _ _
theorem size_pos (d : Nat) : 0<pieces d := Nat.gcd_pos_of_pos_right _ (by decide)
theorem units (d : Nat) : pieces d*pace d=d := Nat.mul_div_cancel' (divide d)

theorem step_pos (u : 0<d) : 0<pace d :=
  Nat.div_pos (Nat.le_of_dvd u (divide d)) (size_pos _)

theorem roots (k d : Nat) : k*6%d=0 ↔ pace d ∣ k := by
  have c : Nat.Coprime (pace d) (6/pieces d) :=
    Nat.coprime_div_gcd_div_gcd (size_pos d)
  have v : pieces d*(6/pieces d)=6 := Nat.mul_div_cancel' (six d)
  have t : d ∣ k*6 ↔ pace d ∣ 6/pieces d*k := by
    rw [← Nat.mul_dvd_mul_iff_left (b:=pace d) (size_pos d),units,← Nat.mul_assoc,v,Nat.mul_comm k 6]
  exact ⟨fun h => c.dvd_of_dvd_mul_left (t.mp (Nat.dvd_of_mod_eq_zero h)),
    fun h => Nat.mod_eq_zero_of_dvd (t.mpr (Nat.dvd_mul_left_of_dvd h _))⟩

theorem interval (u : 0<d) (v : i<pieces d) : pace d*i<d := by
  have m := Nat.mul_lt_mul_of_pos_right v (step_pos u)
  rwa [units,Nat.mul_comm i] at m

theorem copies (v : k<d) (h : k*6%d=0) :
    ∃ i<pieces d,k=pace d*i := by
  obtain ⟨i,a⟩ := (roots k d).mp h
  refine ⟨i,?_,a⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=pace d)
  rwa [units,Nat.mul_comm i,← a]

end Xinghan.Marked.Listen.Hear.Census.Turn
