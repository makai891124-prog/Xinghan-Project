import FifteenFareFinalGroup

/-!
只对真的输入计费。删去没有可行旧表的分支，保留每个真实输入的回答序列，同时控制整棵树的高度和费用。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}

def play (s : Physical) (x : State) := see x (translate shape s)

def spent (s : Physical) (x : State) : Nat :=
  match s with
  | stop => 0
  | fork p k => fee p + spent (k (lamp (shape p) x)) x

def safe (g : Event) (s : Physical) (n m : Nat) :=
  ∀ x,g x=true → (play s x).length≤n ∧ spent s x≤m

theorem step (p : Probe) (k : Bool → Physical) (x : State) :
    play (fork p k) x = lamp (shape p) x :: play (k (lamp (shape p) x)) x := by
  rw [play,translate,see,logBits]; rfl

theorem bounds (s : Physical) (x : State) :
    (play s x).length ≤ depth s ∧ spent s x ≤ worst fee s := by
  induction s with
  | stop => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | fork p k ih =>
    rw [step,spent,depth,worst,List.length_cons]
    have h := ih (lamp (shape p) x)
    cases t : lamp (shape p) x <;> rw [t] at h <;> omega

theorem shrink {k : Bool → Physical} (h : safe g (fork p k) n m) (v : Bool) :
    safe (branch g (shape p) v) (k v) (n-1) (m-fee p) := by
  intro x t
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp t
  have a := h x i
  rw [step,spent,of_decide_eq_true j,List.length_cons] at a
  omega

theorem prune (h : safe g s n m) :
    ∃ t : Physical, depth t ≤ n ∧ worst fee t≤m ∧
      ∀ x,g x=true → play t x=play s x := by
  induction s generalizing g n m with
  | stop => exact ⟨stop,Nat.zero_le _,Nat.zero_le _,fun _ _ => rfl⟩
  | fork p k ih =>
    by_cases o : ∃ x, g x=true
    · obtain ⟨x,i⟩ := o
      have q := h x i
      rw [step,spent,List.length_cons] at q
      obtain ⟨l,b,c,d⟩ := ih false (shrink h false)
      obtain ⟨r,b',c',d'⟩ := ih true (shrink h true)
      refine ⟨fork p (fun z => if z then r else l),?_,?_,?_⟩
      · simp only [depth,Bool.false_eq_true,ite_false,ite_true]
        omega
      · simp only [worst,Bool.false_eq_true,ite_false,ite_true]
        omega
      intro y f
      rw [step,step]
      cases w : lamp (shape p) y
      · exact congrArg (List.cons false) (d y (by simp [branch,f,w]))
      · exact congrArg (List.cons true) (d' y (by simp [branch,f,w]))
    exact ⟨stop,Nat.zero_le _,Nat.zero_le _,fun y f => (o ⟨y,f⟩).elim⟩

end Xinghan.Marked.Listen.Hear.Fee
