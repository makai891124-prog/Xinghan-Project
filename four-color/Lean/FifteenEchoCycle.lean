import FifteenEchoCharge

/-!
将 m 个未知位置和参照位排成一个圈。经过非零值至少有两次变化。圈长若为奇数，补一个与起点同值的位置，在此处只多一条永不变化的边。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

variable {n : Nat}

def run (i : Nat) : Nat → List Link
  | 0 => []
  | k+1 => (i,i+1) :: run (i+1) k

theorem run_length (i k : Nat) : (run i k).length=k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [run,ih]

theorem run_join (i k l : Nat) : run i (k+l) = run i k ++ run (i+k) l := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add,run,run]
    rw [ih]
    simp [Nat.add_assoc,Nat.add_comm 1]

theorem run_blank (w : Word n) (i k : Nat) (h : hits w (run i k)=0) :
    wire w i=wire w (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp [hits,run,ask] at h
    rw [show i+(k+1)=i+1+k by omega]
    exact h.1.trans (ih _ h.2)

theorem run_cost {w : Word n} {i j k} (lo : i≤j) (hi : j≤i+k)
    (a : wire w i = false) (b : wire w j=true) (c : wire w (i+k)=false) :
    2≤hits w (run i k) := by
  have u : 0 < hits w (run i (j-i)) := by
    apply Nat.pos_of_ne_zero
    intro m
    have r := run_blank w i _ m
    rw [a,show i+(j-i)=j by omega,b] at r
    contradiction
  have v : 0 < hits w (run j (i+k-j)) := by
    apply Nat.pos_of_ne_zero
    intro m
    have r := run_blank w j _ m
    rw [b,show j+(i+k-j)=i+k by omega,c] at r
    contradiction
  have s := run_join i (j-i) (i+k-j)
  rw [show j-i+(i+k-j)=k by omega,show i+(j-i)=j by omega] at s
  rw [s,hits_append]
  omega

theorem exists_high {w : Word n} (u : w≠zero n) : ∃ j, j≤n ∧ wire w j=true := by
  apply Classical.byContradiction
  intro h
  apply u
  funext i
  have e : wire w (i.val+1)≠true := fun t => h ⟨_,by omega,t⟩
  rw [wire_letter] at e
  simp [zero,e]

def cycle (n : Nat) := run 0 (n+1)
def half (n : Nat) := (n+2)/2

theorem over (w : Word n) {j} (h : n<j) : wire w j=false := by
  simp [wire,Nat.not_le.mpr h]

theorem twice {w : Word n} (u : w≠zero n) : 2≤hits w (cycle n) := by
  obtain ⟨j,m,b⟩ := exists_high u
  exact run_cost (Nat.zero_le j) (by omega) (wire_zero w) b (over _ (by omega))

theorem padded (w : Word n) : hits w (cycle n) =
    hits w (run 0 (half n)) + hits w (run (half n) (half n)) := by
  have e := run_join 0 (half n) (half n)
  rw [Nat.zero_add] at e
  rw [← hits_append,← e]
  have p : half n+half n=n+1 ∨ half n+half n=n+2 := by unfold half;omega
  rcases p with h|h
  · rw [h];rfl
  rw [h,run_join 0 (n+1) 1,hits_append,Nat.zero_add]
  have a : wire w (n+1)=false := over w (by omega)
  have b : wire w (n+1+1)=false := over w (by omega)
  simp [run,hits,ask,a,b,cycle]

end Xinghan.Marked.Contact.Span.Echo
