import FifteenRecallRoute

/-!
时长已知且圈长为奇数时，仅需记斜走总次数模 2n。相同列号漏掉的区别正是绕过圈界的奇偶。若还不到 2n 步，可用状态数进一步减少。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

theorem strip (h : i<2*n) : i=i%n ∨ i=i%n+n := by
  by_cases q : i<n
  · exact .inl (Nat.mod_eq_of_lt q).symm
  right
  rw [Nat.mod_eq_sub_mod (by omega : n≤i),Nat.mod_eq_of_lt (by omega : i-n<n)]
  omega

theorem short (o : n%2=1) (h : i<2*n) (k : j<2*n) (a : i%n=j%n)
    (b : i%2=j%2) : i=j := by
  rcases strip h with h|h <;> rcases strip k with k|k <;> omega

theorem fold (o : n%2=1) : i%(2*n)=j%(2*n) ↔ i%n=j%n ∧ i%2=j%2 := by
  have p : 0<2*n := by omega
  constructor
  · intro q
    have a := congrArg (· % n) q
    have b := congrArg (· % 2) q
    rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_mod] at a
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod] at b
    exact ⟨a,b⟩
  rintro ⟨a,b⟩
  apply short o (Nat.mod_lt _ p) (Nat.mod_lt _ p)
  · rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_mod,a]
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,b]

def small (n : Nat) (w : List Bool) := sl w%(2*n)

theorem reduced (o : n%2=1) (t : w.length=v.length) :
    Same n w v ↔ small n w=small n v := by
  rw [exact (by omega : 0<n),small,small,fold o,clock,clock,Prod.mk.injEq]
  have a := counts w
  have b := counts v
  omega

def limit (n k : Nat) := min (k+1) (2*n)

theorem inside (p : 0<n) (w : List Bool) : small n w < limit n w.length := by
  have t := Nat.mod_lt (sl w) (by omega : 0<2*n)
  have a := Nat.mod_le (sl w) (2*n)
  have b := counts w
  unfold small limit
  omega

def atTime (k i : Nat) := word i (k-i)

theorem exact_example (h : i<limit n k) :
    (atTime k i).length=k ∧ small n (atTime k i) = i := by
  unfold limit at h
  simp only [atTime,word_len,small,word_s, Nat.mod_eq_of_lt (by omega : i<2*n),and_true]
  omega

end Xinghan.Marked.Recall
