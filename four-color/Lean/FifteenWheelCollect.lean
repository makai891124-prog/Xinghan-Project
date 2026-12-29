import FifteenWheelPlace

/-!
上圈、下圈、横档三处的实际点逐个乘入。上圈和下圈相加，横档的一次式保留在横档上。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type}
def singles (s : List α) (d : α → Nat) :=
  s.flatMap fun i => List.replicate (d i) [i]

theorem on_rails (s : List α) (t b : α → Nat) :
    (rails s t b).map tag=singles s (fun i => t i+b i) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp [rails,singles,tag] at *
    rw [ih,← List.append_assoc];simp

theorem together (ls rs : List (List α)) (c : α → P) :
    gates (ls++rs) c=gates ls c * gates rs c := by
  induction ls <;> simp_all [gates,massoc]

theorem on_bars (p : List (α × α)) (r : α → Nat) (c : α → P) :
    gates (forms p) c * gates ((crosses p r).map tag) c = gates (loaded p r) c := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    change wire [z.1,z.2] c * gates (forms p) c *
      gates ((List.replicate (r z.1) (Edge.rung z.1 z.2) ++ crosses p r).map tag) c =
      gates (List.replicate (r z.1+1) [z.1,z.2]++loaded p r) c
    rw [List.map_append,List.map_replicate,List.replicate_succ,List.cons_append,
        gates,together,together,swapMul,massoc,ih]
    rfl

variable [DecidableEq α]
variable {s : List α}

theorem shift_one (h : s.Nodup) {x : α} (m : x∈s) (k : Nat) (ls : List (List α))
    (d : α → Nat) :
    doubled s (List.replicate k [x]++ls) d=doubled s ls (more x k d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,gate_expansion s h [x] (by simpa using m),
        aggregate,aggregate,add0,ih]
    change doubled s ls (more x k (more x 1 d))=_
    rw [more_add,Nat.add_comm 1]

theorem shift_many (h : s.Nodup) (v : List α) (l : v.Nodup) (w : v⊆s)
    (d f : α → Nat) (ls : List (List α)) :
    doubled s (singles v f++ls) d=
    doubled s ls (fun x => if x∈v then d x+f x else d x) := by
  induction v generalizing d with
  | nil => simp [singles]
  | cons i v ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp l
    change doubled s ((List.replicate (f i) [i]++singles v f)++ls) d=_
    rw [List.append_assoc,shift_one h (w List.mem_cons_self),
      ih t (fun _ m => w (List.mem_cons_of_mem _ m))]
    apply congrArg (doubled s ls)
    funext x
    by_cases z : x=i
    · subst x;simp [n,more_at]
    simp [z,other z]

theorem all_single (h : s.Nodup) (f : α → Nat) (ls : List (List α)) :
    doubled s (singles s f++ls) (fun _ => 0)=doubled s ls f := by
  rw [shift_many h _ h (fun _ m => m),doubled,doubled]
  apply read_congr
  intro x m
  simp [cupShift,m]

end Xinghan.Marked.Wheel
