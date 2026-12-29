import FifteenWheelStep

/-!
逐列消去。从上一个横档带来 i 份，在最后一列预留 j 份。两处若合为同一列，必须同时计算。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type}

def rungs (r : α → Nat) : List α → List (List α)
  | x::y::s => List.replicate (r x+1) [x,y] ++ rungs r (y::s)
  | _ => []

def allRows (r : α → Nat) (x a : α) (s : List α) :=
  List.replicate (r a+1) [a,x] ++ rungs r (x::s)

theorem uses_rungs (r : α → Nat) (s : List α) : used s (rungs r s) := by
  induction s with
  | nil => simp [rungs,used]
  | cons x s ih =>
    cases s with
    | nil => simp [rungs,used]
    | cons y t =>
      intro v m i h
      rw [rungs] at m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
        simp at h;rcases h with rfl|rfl <;> simp
      exact List.mem_cons_of_mem x (ih _ m _ h)

theorem uses_rows {x a : α} {s : List α} (e : (x::s).getLast?=some a)
    (r : α → Nat) : used (x::s) (allRows r x a s) := by
  intro v m i h
  rcases List.mem_append.mp m with m|m
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp m
    simp at h
    rcases h with rfl|rfl
    · exact List.mem_of_getLast? e
    exact List.mem_cons_self
  exact uses_rungs _ _ _ m _ h

theorem rows_length {x a : α} {s : List α} (e : (x::s).getLast?=some a)
    (r : α → Nat) : (allRows r x a s).length=(x::s).length+timesUsed (x::s) r := by
  induction s generalizing x with
  | nil =>
    simp at e;subst a
    simp [allRows,rungs,timesUsed,Nat.add_comm]
  | cons y s ih =>
    have t := ih (x:=y) e
    simp only [allRows,List.length_append,List.length_replicate] at t
    rw [allRows,rungs,List.length_append,List.length_replicate,List.length_append,
        List.length_replicate,List.length_cons,timesUsed]
    omega

def march (d r : α → Nat) : List α → Nat → Nat → Bool
  | [],_,_ => false
  | [x],i,j => decide (d x+i+j=2)
  | x::y::s,i,j => (advance (r x) (d x+i)).any (fun v => march d r (y::s) v j)

variable [DecidableEq α]

theorem block {x y : α} {s : List α} (n : x∉y::s) (f r : α → Nat) :
    coefficient (x::y::s) (rungs r (x::y::s)) f =
    divide (r x) (fun u v => if f x+u=2 then
      coefficient (y::s) (rungs r (y::s)) (more y v f) else 0) := by
  have z : x≠y := fun e => n (by rw [e];simp)
  rw [rungs,split_block (x:=x) (y:=y) List.mem_cons_self (by simp)]
  apply divide_same
  intro u v _
  rw [peel n (uses_rungs _ _),more_off n,more_at,other z]

theorem sweep (x : α) (s : List α) {a : α} (h : (x::s).Nodup)
    (e : (x::s).getLast?=some a) (d r : α → Nat) (i j : Nat) :
    coefficient (x::s) (rungs r (x::s)) (more x i (more a j d)) =
    bit (march d r (x::s) i j) := by
  induction s generalizing x i with
  | nil =>
    simp at e;subst a
    simp [march,rungs,coefficient,bit,more_at,Nat.add_right_comm]
  | cons y s ih =>
    obtain ⟨n,k⟩ := List.nodup_cons.mp h
    have b : x≠a := fun l => n (l.symm ▸ List.mem_of_getLast? (show (y::s).getLast?=some a from e))
    rw [block n,more_at,other b,march,← split_next]
    apply divide_same
    intro u v _
    rw [more_swap y x,more_off n,ih y k e]

end Xinghan.Marked.Wheel
