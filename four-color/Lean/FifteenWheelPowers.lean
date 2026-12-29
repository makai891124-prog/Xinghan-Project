import FifteenWheelRecipe

/-!
特征二中两份相同一次式只留下两个平方项。四份相同一次式不可能贡献每个盘各取两次的系数。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type} [DecidableEq α]

def more (x : α) : Nat → (α → Nat) → α → Nat
  | 0,d => d
  | n+1,d => raiseAt x (more x n d)

theorem more_at (x : α) (n : Nat) (d : α → Nat) : more x n d x=d x+n := by
  induction n <;> simp_all [more,raise_eq,Nat.add_assoc]

theorem other {x y : α} (n : x≠y) (k : Nat) (d : α → Nat) : more y k d x=d x := by
  induction k <;> simp_all [more,raise_other n]

theorem more_add (x : α) (m n : Nat) (d : α → Nat) :
    more x m (more x n d)=more x (n+m) d := by
  induction m <;> simp_all [more]

theorem more_swap (x y : α) (m n : Nat) (d : α → Nat) :
    more x m (more y n d)=more y n (more x m d) := by
  by_cases e : x=y
  · subst y; rw [more_add,more_add,Nat.add_comm m]
  funext i
  by_cases z : i=x
  · subst i
    rw [other e,more_at,other e,more_at]
  by_cases t : i=y
  · subst i
    rw [other z,more_at,more_at,other z]
  rw [other z,other t,other t,other z]

theorem more_off {s : List α} {x : α} (a : x∉s) (ls : List (List α))
    (k : Nat) (d : α → Nat) : coefficient s ls (more x k d)=coefficient s ls d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [more,off_grid _ _ a,ih]

theorem high {s : List α} {x : α} (m : x∈s) (ls : List (List α))
    {d : α → Nat} (h : 2<d x) : coefficient s ls d=0 := by
  induction ls generalizing d with
  | nil =>
    rw [coefficient]
    split
    next w => exact False.elim (Nat.ne_of_gt h (of_decide_eq_true (List.all_eq_true.mp w x m)))
    rfl
  | cons v ls ih =>
    rw [coefficient]
    induction v with
    | nil => rfl
    | cons i v l =>
      have r : 2<raiseAt i d x := by unfold raiseAt;split <;> omega
      rw [aggregate,ih r,zero_add,l]

theorem square {s : List α} (x y : α) (ls : List (List α)) (d : α → Nat) :
    coefficient s ([x,y]::[x,y]::ls) d =
    coefficient s ls (more x 2 d)+coefficient s ls (more y 2 d) := by
  rw [expand_two,expand_two,expand_two,raise_swap x y,assocQ,← assocQ _ _ (coefficient _ _ (raiseAt y (raiseAt y d))),
      doubleQ,zero_add]
  rfl

theorem fourth {s : List α} {x y : α} (hx : x∈s) (hy : y∈s)
    (ls : List (List α)) (d : α → Nat) :
    coefficient s ([x,y]::[x,y]::[x,y]::[x,y]::ls) d=0 := by
  rw [square,square,square,more_swap x y,assocQ,
      ← assocQ _ _ (coefficient _ _ (more y 2 (more y 2 d))),doubleQ,zero_add,more_add,more_add]
  rw [high hx _ (by rw [more_at];omega),high hy _ (by rw [more_at];omega),add0]

def divide (r : Nat) (f : Nat → Nat → Q) : Q :=
  match r with
  | 0 => f 1 0 + f 0 1
  | 1 => f 2 0 + f 0 2
  | 2 => f 2 1 + f 1 2
  | _ => 0

theorem split_block {s : List α} {x y : α} (hx : x∈s) (hy : y∈s)
    (r : Nat) (ls : List (List α)) (d : α → Nat) :
    coefficient s (List.replicate (r+1) [x,y] ++ ls) d =
      divide r (fun u v => coefficient s ls (more x u (more y v d))) := by
  match r with
  | 0 => exact expand_two x y s ls d
  | 1 => exact square x y ls d
  | 2 =>
    change coefficient s ([x,y]::[x,y]::[x,y]::ls) d=_
    rw [expand_two,square,square]
    change coefficient _ _ (more x 2 (more x 1 d)) + coefficient _ _ (more y 2 (more x 1 d)) +
      (coefficient _ _ (more x 2 (more y 1 d)) + coefficient _ _ (more y 2 (more y 1 d)))=_
    rw [more_add,more_add,high hx _ (by rw [more_at];omega),
        high hy _ (d:=more y (1+2) d) (by rw [more_at];omega),zero_add,add0,more_swap y x,plusQ]
    rfl
  | k+3 =>
    simp only [List.replicate_succ,List.cons_append]
    exact fourth hx hy _ d

end Xinghan.Marked.Wheel
