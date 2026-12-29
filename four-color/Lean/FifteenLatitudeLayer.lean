import FifteenLatitudeTurn

/-!
相邻两层的改动点必须相接，否则下层原来的相邻两点与上层改动点将同组，三点无法在组内用两位取值交替。相接时顺逆两种转换不仅足够，而且由跨层边强制。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

theorem different_bit {a : Bool} : a ≠ !a := by cases a <;> decide

theorem steps {l : Nat} (h : 2≤n) (o : n%2=1) (e : slope x y)
    (z : slope i j) (b : base l x i = base (l+1) y j) :
    value x w i ≠ value y (advance x y w) j := by
  by_cases t : i=x
  · subst i
    by_cases u : j=y
    · subst j; simp [base,plus_one] at b
    rw [at_cut,down h o e z u]
    exact different_bit
  by_cases u : j=y
  · subst j
    rw [at_cut,up h o e z t]
    exact different_bit
  simp [base,t,u,plus_one] at b

def Interlock (l : Nat) (x y : Fin n) (a b : Fin n → Bool) :=
  ∀ i j, slope i j → base l x i = base (l+1) y j → a i ≠ b j

theorem must {l : Nat} {a b : Fin n → Bool}
    (m : Interlock l x y a b)
    (d : ∀ j, base (l+1) y j = base (l+1) y (successor j) → b j≠b (successor j)) :
    slope x y := by
  apply Classical.byContradiction
  intro e
  have v : previous x ≠ y := fun z => e ((next_slope x y).mpr (.inr z.symm))
  have u : x ≠ y := fun z => e (.inl z)
  have f := d (previous x) (by simp [base,v,next_prev,u])
  rw [next_prev] at f
  have a0 := m x x (.inl rfl) (by simp [base,u,plus_one])
  have a1 := m x (previous x) (.inr (next_prev _).symm) (by simp [base,v,plus_one])
  exact f (Meeting.agree_bool a1 a0)

theorem forced_turn {l : Nat} {a b : Color} (h : 2≤n) (o : n%2=1) (e : slope x y)
    (m : Interlock l x y (value x a) (value y b)) : b = advance x y a := by
  rcases e with rfl|rfl
  · have z := m x (previous x) (.inr (next_prev _).symm)
      (by simp [base,moves_back h,plus_one])
    have t := m (successor x) x (.inr rfl) (by simp [base,moves h,plus_one])
    rw [at_cut,show value x b (previous x)=b.2 from by
      simpa [next_prev] using at_prev (i := previous x) o h b] at z
    rw [at_next h,at_cut] at t
    rw [advance,ite_eq_left rfl,MovingOrigin.cw]
    exact Prod.ext (Meeting.agree_bool t (Ne.symm different_bit)) (Meeting.agree_bool z different_bit)
  have z := m (successor y) (successor y) (.inl rfl) (by simp [base,moves h,plus_one])
  have t := m y y (.inl rfl) (by simp [base,Ne.symm (moves h y),plus_one])
  rw [at_cut,at_next h] at z
  rw [at_prev o h,at_cut] at t
  rw [advance,ite_eq_right (moves h y),MovingOrigin.ccw]
  exact Prod.ext (Meeting.agree_bool t different_bit) (Meeting.agree_bool (Ne.symm different_bit) z.symm)

end Xinghan.Marked.Latitude
