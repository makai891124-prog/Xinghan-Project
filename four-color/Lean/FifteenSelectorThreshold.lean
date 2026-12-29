import FifteenSelectorWitness

/-!
只准观察筛选结果能否正确回答所有未来问题的充要条件。若条件失效，可在 n+1 步内找出相反灯号。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

theorem threshold (h : 0<n) (d : p<q) :
    Separates n p q r k ↔ Safe p q r k := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro t
    obtain ⟨w,x,u⟩ := opening d t
    exact distinguish h w (a _ _ x x (double_record.mpr u))
  intro e w v a _ t
  rw [faithful d e a t]
  exact observable rfl

theorem completely_off (h : 0<n) (q r : Nat) :
    Separates n q q r k ↔ k=0 := by
  constructor
  · intro f
    by_cases b : k=0
    · exact b
    have a : ambiguous q q r [] := by simp [ambiguous,lows,jumps,width]
    have u : ([] : History).length+1≤k := by simp; omega
    exact False.elim (distinguish h [] (f _ _ u u (double_record.mpr a)))
  rintro rfl w v a b _
  have j : w=[] := List.eq_nil_of_length_eq_zero (by omega)
  have t : v=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [j,t]
  exact observable rfl

theorem first_loss (h : 0<n) (k : Nat) :
    (Separates n 1 4 15 k ↔ k<8) ∧
    (Separates n 1 2 15 k ↔ k<4) ∧
    (Separates n 3 4 15 k ↔ k<3) ∧
    (Separates n 1 16 15 k ↔ k<17) := by
  rw [threshold h (by decide : 1<4),threshold h (by decide : 1<2),
      threshold h (by decide : 3<4),threshold h (by decide : 1<16)]
  unfold Safe
  omega

theorem always (h : 0<n) (d : p<q) :
    (∀ k, Separates n p q r k) ↔ p*(r+1)<q := by
  constructor
  · intro a
    have j := (threshold h d).mp (a (r+2))
    unfold Safe at j
    omega
  intro b k
  have j := Nat.mul_le_mul_left p (Nat.min_le_left (r+1) k)
  exact (threshold h d).mpr ⟨by omega,.inr b⟩

theorem lift_failure (h : 3≤n) (d : p<q) (e : ¬Safe p q r k) :
    ∃ w v t : History, w.length≤k ∧ v.length=w.length ∧
      record p q r v=record p q r w ∧ t.length≤n+1 ∧
      Home n (t++v) ∧ ¬Home n (t++w) := by
  obtain ⟨z,b,u⟩ := opening d e
  have f := double_record.mpr u
  have a : ¬By n (n+1) (false::z) (true::z) :=
    fun j => distinguish (by omega) z (enough (by omega) j)
  apply Classical.byContradiction
  intro m
  apply a
  intro t l
  exact ⟨fun y => Classical.byContradiction (fun x => m ⟨true::z,false::z,t,b,rfl,f,l,y,x⟩),
    fun y => Classical.byContradiction (fun x => m ⟨false::z,true::z,t,b,rfl,f.symm,l,y,x⟩)⟩

end Xinghan.Marked.Selector
