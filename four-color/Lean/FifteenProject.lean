import FifteenWeight

/-!
把三条边加起来等于零的约束，拆成指数的一条齐次等式和一条不等式。
先在所有顶点上施行等式投影，再在所有顶点上排除相等。
每一步只平移同一张边标记表，计算完全在标记侧进行。
-/

namespace Xinghan.Marked

open Q

variable {E : Type}

def total (v : Star E) (c : E → P) := c v.1 + c v.2.1 + c v.2.2
def turn (v : Star E) (c : E → P) := c v.1 + -c v.2.1

def planeFactor (i : P) : Q := 1 + exp i + exp (-i)
def turnFactor (i : P) : Q := exp i + exp (-i)

theorem turn_neq (i : P) : turnFactor i = if i = .z then 0 else 1 := by
  cases i <;> rfl

theorem factor_ok (v : Star E) (c : E → P) (h : passes v c) :
    planeFactor (total v c) = 1 ∧ turnFactor (turn v c) = 1 := by
  unfold passes at h
  rw [sum_zero_iff,split_iff] at h
  simp [planeFactor,total,three,h.1,turn_neq,turn,cancelp,h.2]

theorem factor_bad (v : Star E) (c : E → P) (h : ¬ passes v c) :
    planeFactor (total v c) = 0 ∨ turnFactor (turn v c) = 0 := by
  unfold passes at h
  rw [sum_zero_iff,split_iff] at h
  by_cases k : total v c = .z
  · right
    have e := Classical.byContradiction (fun t => h ⟨k,t⟩)
    simp [turn_neq,turn,e]
  left; simp [planeFactor,three,k]

def planes : List (Star E) → (E → P) → Q
  | [], _ => 1
  | v::fs,c => planeFactor (total v c) * planes fs c

def turns : List (Star E) → ((E → P) → Q) → (E → P) → Q
  | [],g,c => g c
  | v::fs,g,c => turnFactor (turn v c) * turns fs g c

theorem turns_scale (fs : List (Star E)) (f g : (E → P) → Q) (c : E → P) :
    turns fs (fun u => f u * g u) c = f c * turns fs g c := by
  induction fs with
  | nil => rfl
  | cons v fs ih => rw [turns,turns,ih,← massoc,prodQ _ (f c),massoc]

theorem test_split (fs : List (Star E)) : test fs = turns fs (planes fs) := by
  funext c
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    have aux : planes (v::fs) = fun u => planeFactor (total v u) * planes fs u := rfl
    rw [turns,aux,turns_scale,← ih]
    by_cases hp : passes v c
    · obtain ⟨p,t⟩ := factor_ok v c hp
      rw [p,t,one_mul,one_mul]
      by_cases hf : Proper fs c
      · rw [test_ok _ _ ((proper_cons _ _ _).mpr ⟨hp,hf⟩),test_ok _ _ hf]
      rw [test_bad _ _ (fun h => hf ((proper_cons _ _ _).mp h).2),test_bad _ _ hf]
    rw [test_bad _ _ (fun h => hp ((proper_cons _ _ _).mp h).1)]
    rcases factor_bad v c hp with p|t
    · rw [p,zero_mul,mul0]
    rw [t,zero_mul]

variable [DecidableEq E]

def diag (v : Star E) (i : P) (d : E → P) :=
  bump v.2.2 i (bump v.2.1 i (bump v.1 i d))

def tilt (v : Star E) (i : P) (d : E → P) :=
  bump v.2.1 (-i) (bump v.1 i d)

def onStar (s : List E) (v : Star E) := v.1 ∈ s ∧ v.2.1 ∈ s ∧ v.2.2 ∈ s

theorem read_diag (s : List E) (hs : s.Nodup) (v : Star E) (hv : onStar s v)
    (i : P) (f : (E → P) → Q) (d : E → P) :
    read s (fun c => exp (i * total v c) * f c) d = read s f (diag v i d) := by
  simp only [total,distpr,exp_add,massoc]
  rw [read_shift s hs _ hv.1,read_shift s hs _ hv.2.1,read_shift s hs _ hv.2.2]; rfl

theorem read_tilt (s : List E) (hs : s.Nodup) (v : Star E) (hv : onStar s v)
    (i : P) (f : (E → P) → Q) (d : E → P) :
    read s (fun c => exp (i * turn v c) * f c) d = read s f (tilt v i d) := by
  have n (x : P) : i * -x = -i * x := by rw [timesp,negmul,timesp _ i,negmul]
  simp only [turn,distpr,n,exp_add,massoc]
  rw [read_shift s hs _ hv.1,read_shift s hs _ hv.2.1]; rfl

def delta (s : List E) (d : E → P) : Q :=
  if s.all (fun e => decide (d e = .z)) then 1 else 0

def plusRow (v : Star E) (r : (E → P) → Q) (d : E → P) : Q :=
  r d + r (diag v .a d) + r (diag v .b d)

def diffRow (v : Star E) (r : (E → P) → Q) (d : E → P) : Q :=
  r (tilt v .a d) + r (tilt v .b d)

def flat (s : List E) : List (Star E) → (E → P) → Q
  | [] => delta s
  | v::fs => plusRow v (flat s fs)

def filterRows : List (Star E) → ((E → P) → Q) → (E → P) → Q
  | [], r => r
  | v::fs, r => diffRow v (filterRows fs r)

/-- Graph and marks only. No call to a coloring routine. -/
def parity (s : List E) (fs : List (Star E)) := filterRows fs (flat s fs)

theorem read_one (s : List E) (d : E → P) : read s (fun _ => 1) d = delta s d := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [read,ih,step]
    unfold delta
    rw [List.all_cons]
    split <;> rename_i h
    · simp only [h, mul1, three]
      simp
    simp [h]

theorem read_planes (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (d : E → P) : read s (planes fs) d = flat s fs d := by
  induction fs generalizing d with
  | nil => exact read_one s d
  | cons v fs ih =>
    have hv := h v (by simp)
    have hc : Covers s fs := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have eq : planes (v::fs) = fun c => planes fs c +
        exp (P.a * total v c) * planes fs c + exp (P.b * total v c) * planes fs c := by
      funext c
      rw [planes,planeFactor,spread,spread,one_mul,atimes,btimes]
    rw [eq,read_add,read_add,read_diag s hs v hv,read_diag s hs v hv,ih hc,ih hc,ih hc]
    rfl

theorem read_turns (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (f : (E → P) → Q) (d : E → P) :
    read s (turns fs f) d = filterRows fs (read s f) d := by
  induction fs generalizing d with
  | nil => rfl
  | cons v fs ih =>
    have hv := h v (by simp)
    have hc : Covers s fs := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have eq : turns (v::fs) f = fun c =>
        exp (P.a * turn v c) * turns fs f c + exp (P.b * turn v c) * turns fs f c := by
      funext c
      rw [turns,turnFactor,spread,atimes,btimes]
    rw [eq,read_add,read_tilt s hs v hv,read_tilt s hs v hv,ih hc,ih hc]
    rfl

theorem parity_eq (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs) :
    parity s fs = Z s fs := by
  funext d
  rw [Z,test_split,read_turns s hs fs h,show read s (planes fs) = flat s fs from
    funext (read_planes s hs fs h)]
  rfl

end Xinghan.Marked
