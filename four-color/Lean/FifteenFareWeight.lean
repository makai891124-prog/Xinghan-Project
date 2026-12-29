import FifteenFareLight

/-!
从路径上数出花四点或更多的题。对需要至少 m 次这种题的记忆再给一个位置，准备做加权容量的归纳。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def bump (p : Probe) : Nat := if 4≤fee p then 1 else 0
def expensive (s : Physical) (x : State) : Nat :=
  match s with
  | stop => 0
  | fork p k => bump p + expensive (k (lamp (shape p) x)) x

def twice (g : Event) (s : Physical) (m : Nat) : Event :=
  fun x => g x && decide (m≤expensive s x)

theorem smaller (g h : Event) (u : ∀ x,g x=true → h x=true) : cards g≤cards h := by
  apply all_step
  intro x
  by_cases a : g x=true
  · rw [u x a,a]; exact Int.le_refl _
  have w := Bool.eq_false_iff.mpr a
  rw [w]; cases h x <;> decide

theorem bonus (g : Event) (s : Physical) (m : Nat) :
    cards (twice g s m) ≤ cards g := smaller _ _ (fun _ e => (Bool.and_eq_true_iff.mp e).1)

theorem shift {m b t : Nat} : decide (m≤b+t) = decide (m-b≤t) := by
  apply Bool.eq_iff_iff.mpr; simp; omega

theorem split_weight (g : Event) (m : Nat) (p : Probe) (k : Bool → Physical) (z : Bool) :
    branch (twice g (fork p k) m) (shape p) z =
      twice (branch g (shape p) z) (k z) (m-bump p) := by
  funext x
  by_cases h : lamp (shape p) x=z
  · simp only [branch,twice,expensive,h,decide_true,Bool.and_true]
    exact congrArg (fun z => g x && z) shift
  simp [branch,twice,h]

theorem discount (h : fee p≠0) : 1+3*bump p ≤ fee p := by
  unfold bump
  split <;> omega

theorem quiet {k : Bool → Physical} (e : exact g (fork p k)) (u : Stratum .b g) (f : fee p=0) :
    exact g (k false) := by
  have i : (shape p).total≠P.b := by
    intro h; have := two_cost h; omega
  have k : branch g (shape p) false=g := by
    funext x
    by_cases a : g x=true
    · have t : lamp (shape p) x=false := different (by rw [u x a]; exact i)
      simp [branch,a,t]
    simp [branch,a]
  have h := less e false
  rwa [k] at h

theorem stripe (u : Stratum .b g) (a : State) (z : Bool) :
    Stratum .b (branch g a z) := fun x h => u x (Bool.and_eq_true_iff.mp h).1

end Xinghan.Marked.Listen.Hear.Fee
