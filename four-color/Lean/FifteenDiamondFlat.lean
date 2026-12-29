import FifteenDiamondProduct

/-!
所有段共用同一个连线值。任意两侧的实现在一处不合，整个乘积便是零。
非零时整个内部的费用只以模三总数进入乘积。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def Clean (n : Nat) (d : Edge → P) := ∀ i<n, turnSum i d ≠ .z

def Flat (k n : Nat) (c : Edge → P) := ∀ i<n, c (i,port)=c (k,port)

theorem succeeds (h : value k n d c ≠ 0) : Clean n d ∧ Flat k n c := by
  induction n with
  | zero => simp [Clean,Flat]
  | succ n ih =>
    rw [value] at h
    have on : out n (prev k n) d c ≠ 0 := fun e => h (by rw [e,zero_mul])
    obtain ⟨w,m⟩ := ih (fun e => h (by rw [e,mul0]))
    have eq : c (prev k n,port) = c (n,port) := by
      by_cases u : c (prev k n,port)=c (n,port)
      · exact u
      exact (on (by simp [out,u])).elim
    have v : c (prev k n,port) = c (k,port) := by
      cases n with
      | zero => rfl
      | succ t => exact m t (Nat.lt_succ_self _)
    constructor <;> intro i t <;> rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|g
    · intro a; exact on (by simp [out,a])
    · exact w i g
    · exact eq.symm.trans v
    exact m i g

theorem uniform (t : Clean n d) (m : Flat k n c) :
    value k n d c = exp (charge (bulk n) d * c (k,port)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u : c (prev k n,port) = c (k,port) := by
      cases n with
      | zero => rfl
      | succ a => exact m a (by omega)
    have eq := m n (Nat.lt_succ_self _)
    have v := t n (Nat.lt_succ_self _)
    rw [value,out,ite_eq_left (u.trans eq.symm),ite_eq_right v,eq,
      ih (fun i a => t i (Nat.lt_succ_of_lt a)) (fun i a => m i (Nat.lt_succ_of_lt a)),
      bulk,charge_append,distp,exp_add]

theorem blocked (t : ¬Clean n d) (k : Nat) : value k n d = fun _ => 0 := by
  funext c
  exact Classical.byContradiction fun h => t (succeeds h).1

def common (n : Nat) (x : P) : Row Edge := spike (ports n) (fun _ => x)

theorem match_all (e : ∀ i<n, c (i,port) = x) : common n x c = 1 := by
  apply spike_hit
  rintro ⟨i,a⟩ m
  obtain ⟨u,rfl⟩ := (mem_ports _ _ _).mp m
  exact e _ u

theorem pinned (u : common n x c ≠ 0) : ∀ i<n, c (i,port)=x := by
  intro i m
  exact spike_case _ _ _ u _ ((mem_ports _ _ _).mpr ⟨m,rfl⟩)

theorem pinned_off (m : k<n) (v : c (k,port)≠x) : common n x c=0 :=
  Classical.byContradiction fun u => v (pinned u _ m)

end Xinghan.Marked.Diamond
