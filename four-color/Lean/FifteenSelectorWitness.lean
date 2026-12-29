import FifteenSelectorVisible

/-!
把命令交替排列到最后一格，最后一格分别填两种字。两种门槛一旦被越过，便有同长、公开记录相同、未来能分开的两段历史。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

/-- Start at false, then alternate, with i changes after the first symbol. -/
def zig : Nat → History
  | 0 => [false]
  | i+1 => (!(zig i).headD false) :: zig i

theorem zig_len (i : Nat) : (zig i).length=i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [zig,List.length_cons,ih]

theorem zig_jumps (i : Nat) : jumps (zig i)=List.replicate i true ++ [false] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z : jump (!(zig i).headD false) (zig i)=true := by
      have u := zig_len i
      cases h : zig i with
      | nil => rw [h] at u; simp at u
      | cons x w => cases x <;> rfl
    rw [zig,jumps,z,ih,List.replicate_succ,List.cons_append]

theorem low_early (a : i+1≤r) : lows r (zig i)=1 := by
  rw [lows,List.take_of_length_le (by rw [jump_len,zig_len];exact a),zig_jumps]
  simp [List.count_replicate]

theorem low_late (r : Nat) : lows r (zig r)=0 := by
  have f : List.take r (List.replicate r true ++ [false])=List.replicate r true := by
    simp
  rw [lows,zig_jumps,f]
  simp [List.count_replicate]

theorem breaks_early (d : p<q) (a : i≤r+1) (b : 2*q≤p*i) :
    ∃ w : History, w.length+1=i ∧ ambiguous p q r w := by
  have t : 2≤i := by
    by_cases h : i≤1
    · have u := Nat.mul_le_mul_left p h
      rw [Nat.mul_one] at u
      omega
    omega
  refine ⟨zig (i-2),by rw [zig_len]; omega,?_⟩
  rw [ambiguous,low_early (by omega),width,zig_len,show i-2+1+1=i by omega,
      Nat.min_eq_right a,Nat.mul_comm q]
  exact b

theorem breaks_late (b : q≤p*(r+1)) :
    ∃ w : History, w.length+1=r+2 ∧ ambiguous p q r w := by
  refine ⟨zig r,by rw [zig_len],?_⟩
  rw [ambiguous,low_late,width,zig_len,Nat.min_eq_left (by omega),Nat.mul_one]
  exact b

theorem opening (d : p<q) (e : ¬Safe p q r k) :
    ∃ w : History, w.length<k ∧ ambiguous p q r w := by
  unfold Safe at e
  by_cases h : 2*q≤p*min (r+1) k
  · obtain ⟨w,l,a⟩ := breaks_early d (Nat.min_le_left _ _) h
    exact ⟨w,by omega,a⟩
  obtain ⟨w,l,a⟩ := breaks_late (p:=p) (q:=q) (r:=r) (by omega)
  exact ⟨w,by omega,a⟩

end Xinghan.Marked.Selector
