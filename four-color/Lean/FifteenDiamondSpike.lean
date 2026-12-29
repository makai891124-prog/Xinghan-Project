import FifteenDiamondSlice

/-!
固定一组边的单次赋值。读数恰好是这组赋值的乘法权。
-/
namespace Xinghan.Marked.Diamond

open Q

variable {E : Type} [DecidableEq E] {s t : List E} {d c b : E → P} {f g : Row E}

def spike : List E → (E → P) → Row E
  | [], _, _ => 1
  | x::r, a, u => if u x = a x then spike r a u else 0

omit [DecidableEq E] in
theorem spike_hit (h : ∀ e ∈ s, c e = b e) : spike s b c = 1 := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [spike,ite_eq_left (h _ List.mem_cons_self),ih (fun i m => h _ (List.mem_cons_of_mem _ m))]

omit [DecidableEq E] in
theorem spike_case (s : List E) (b c : E → P) (h : spike s b c ≠ 0) :
    ∀ e ∈ s, c e = b e := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [spike] at h
    split at h
    next v =>
      intro e m
      rcases List.mem_cons.mp m with rfl|m
      · exact v
      exact ih h _ m
    next => exact (h rfl).elim

theorem spike_put {x : E} (v : x ∉ s) (b c : E → P) (j : P) :
    spike s b (put x j c) = spike s b c := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    simp only [List.mem_cons,not_or] at v
    rw [spike,spike,put_off (Ne.symm v.1),ih v.2]

theorem hit_weight (t : s.Nodup) (b d : E → P) :
    read s (spike s b) d = weight s d b := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨off,n⟩ := List.nodup_cons.mp t
    rw [read,weight]
    simp only [spike,put_at,spike_put off]
    cases b x <;> simp [read_zero,ih n,step,mul0,add0,zero_add,timesz,timesa,timesb,exp_zero,one_mul]

end Xinghan.Marked.Diamond
