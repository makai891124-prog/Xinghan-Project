import FifteenRecallClock

/-!
只问一次“是否都回来了”。每段历史有一组标准的归零指令，给出斜走次数与直走次数就够。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

def neg (n i : Nat) := if i=0 then 0 else n-i

theorem neg_lt (p : 0<n) (h : i<n) : neg n i<n := by unfold neg; split <;> omega

theorem neg_neg (h : i<n) : neg n (neg n i)=i := by unfold neg; split <;> split <;> omega

theorem sum_test (hi : i<n) (hj : j<n) : (i+j)%n=0 ↔ j=neg n i := by
  by_cases a : i+j<n
  · rw [Nat.mod_eq_of_lt a]
    unfold neg
    split <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : n≤i+j),Nat.mod_eq_of_lt (show i+j-n<n by omega)]
  unfold neg
  split <;> omega

def finish (n : Nat) (x : Nat × Nat) :=
  (neg n x.1,(neg n x.1+x.2)%4)

def goal (n : Nat) (w : List Bool) := finish n (clock n w)

theorem bounds (p : 0<n) (w : List Bool) : (goal n w).1<n ∧ (goal n w).2<4 :=
  ⟨neg_lt p (Nat.mod_lt _ p),Nat.mod_lt _ (by decide)⟩

theorem finish_eq (p : 0<n) : goal n w = goal n v ↔ clock n w=clock n v := by
  refine ⟨fun e => ?_,congrArg _⟩
  have l := congrArg (fun t => neg n t.1) e
  change neg n (neg n (sl w%n)) = neg n (neg n (sl v%n)) at l
  rw [neg_neg (Nat.mod_lt _ p),neg_neg (Nat.mod_lt _ p)] at l
  simp only [goal,finish,clock,Prod.mk.injEq,l] at e ⊢
  have a (i j k : Nat) (h : i<4) (z : j<4) (t : (k+i)%4=(k+j)%4) : i=j := by omega
  exact ⟨trivial,a _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) e.2⟩

theorem reset_at (h : i<n) (k : j<4) :
    Home n (word i j ++ w) ↔ goal n w=(i,j) := by
  rw [Home,clock_join]
  simp only [plus,goal,finish,clock,word_s,word_t,
    Nat.mod_eq_of_lt h,Prod.mk.injEq]
  rw [Nat.add_comm i,sum_test (Nat.mod_lt _ (by omega)) h]
  by_cases e : i=neg n (sl w%n)
  · rw [e]; omega
  simp [e,Ne.symm e]


def sample (n i j : Nat) := word (neg n i) ((neg n i+i+3*j)%4)

theorem onto (h : i<n) (t : j<4) : goal n (sample n i j) = (i,j) := by
  simp only [goal,finish,sample,clock,word_s,word_t,
    Nat.mod_eq_of_lt (neg_lt (by omega) h),neg_neg h,Prod.mk.injEq]
  refine ⟨trivial,?_⟩
  generalize neg n i=x
  rw [Nat.add_mod_mod]
  omega

theorem exact (p : 0<n) : Same n w v ↔ clock n w=clock n v := by
  refine ⟨fun e => (finish_eq p).mp ?_,observable⟩
  obtain ⟨a,b⟩ := bounds p w
  exact ((reset_at a b).mp ((e _).mp ((reset_at a b).mpr rfl))).symm

theorem finish_formula (p : 0<n) (t w : List Bool) : Home n (t++w) ↔
    (goal n w).1 = sl t%n ∧
    (st t)%4=(sl t+(clock n w).2)%4 := by
  rw [Home,clock_join,plus,Prod.mk.injEq,Nat.add_comm (clock n t).1,
    clock,clock, sum_test (Nat.mod_lt _ p) (Nat.mod_lt _ p),eq_comm (a:=sl t%n)]
  simp only [goal,finish,clock]
  exact and_congr_right (fun _ => by omega)

theorem least (h : 3≤n) (e : Home n (t++w)) :
    (goal n w).1 + (goal n w).2 ≤ t.length := by
  have p : 0<n := by omega
  obtain ⟨a,b⟩ := (finish_formula p t w).mp e
  have u := counts t
  have l : (goal n w).2 = ((goal n w).1+(clock n w).2)%4 := rfl
  by_cases k : sl t<n
  · rw [a,Nat.mod_eq_of_lt k,← b] at l
    rw [Nat.mod_eq_of_lt k] at a
    omega
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ sl t)] at a
  have z := Nat.mod_le (sl t-n) n
  omega

end Xinghan.Marked.Recall
