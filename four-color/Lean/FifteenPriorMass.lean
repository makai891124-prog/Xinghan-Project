import FifteenPriorPick

/-!
每份第 2 组记忆可独立指定自然数权重。权重只影响付费，成功要求依旧覆盖整个第 2 组，含权重为零的输入。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

abbrev Weights := State → Nat

def pay (w : Weights) (s : Physical) := all fun x => (w x:Int)*minutes s x
def mass (w : Weights) (g : Event) := all fun x => (w x:Int)*yes (g x)
def size (w : Weights) := mass w (dimmed [])

variable {W : Weights}

theorem all_zero : all (fun _ => 0)=0 := rfl

theorem mass_ok (W : Weights) (g : Event) : 0≤mass W g := by
  rw [← all_zero]
  apply all_step
  intro x
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  cases g x <;> decide

theorem mass_le (u : Holds g h) : mass W g≤mass W h := by
  apply all_step
  intro x
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  cases v : g x
  · cases h x <;> decide
  rw [u _ v]; decide

theorem people_le (W : Weights) (F : Paint) : mass W (people F)≤size W := by
  apply mass_le
  intro x h
  exact waits.mpr ⟨(lives.mp h).1,by simp⟩

theorem basic_sum (W : Weights) :
    all (fun x => (W x:Int)*basic x)=5*size W := by
  have u : (fun x => (W x:Int)*basic x)=
      fun x => 5*((W x:Int)*yes (dimmed [] x)) := by
    funext x
    by_cases k : x.total=P.b <;> simp [k,basic,dimmed,yes,Int.mul_comm]
  rw [u]
  simp only [all,four_scale,tri_scale,size,mass]

theorem pay_nonneg (W : Weights) (s : Physical) : 0≤pay W s := by
  rw [← all_zero]
  apply all_step
  intro x
  apply Int.mul_nonneg (Int.natCast_nonneg _)
  unfold minutes;split <;> omega

theorem less_time {s' : Physical} (h : ∀ d, Second d → (execute d s).length≤(execute d s').length) :
    pay W s≤pay W s' := by
  apply all_step
  intro x
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  unfold minutes
  split
  next i =>
    have t : Second (fill x) := by rwa [Second,saved]
    exact Int.ofNat_le.mpr (h _ t)
  exact Int.le_refl _

end Xinghan.Marked.Listen.Hear.Prior
