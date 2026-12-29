import FifteenWheelChain

/-!
一条行走记录只带一个比特，表示前一个横档是否选了当前位置。走到底时，还需与闭合的横档核对。
-/
namespace Xinghan.Marked.Wheel

open Q

def walk : List Nat → Bool → Bool → Bool
  | [],i,j => i==j
  | d::ds,i,j =>
    if d+i.toNat=1 then walk ds false j
    else if d+i.toNat=2 then walk ds true j else false

def bit (i : Bool) : Q := if i then 1 else 0

theorem step (ds : List Nat) (d : Nat) (i j : Bool) :
    bit (walk (d::ds) i j) =
    (if d+i.toNat=1 then bit (walk ds false j) else 0) +
    (if d+i.toNat=2 then bit (walk ds true j) else 0) := by
  rw [walk]
  split
  · rw [ite_eq_right (by omega),add0]
  rw [zero_add]
  split <;> rfl

theorem join (a b : List Nat) (i j : Bool) :
    walk (a++b) i j =
      ((walk a i false && walk b false j) || (walk a i true && walk b true j)) := by
  induction a generalizing i with
  | nil => cases i <;> simp [walk]
  | cons d a ih =>
    simp only [List.cons_append,walk]
    split
    · exact ih false
    split
    · exact ih true
    simp

variable {α : Type} [DecidableEq α]

def pay (x a : α) (d : α → Nat) (i j : Bool) :=
  let e := if j then d else raiseAt a d
  if i then raiseAt x e else e

theorem pay_at {x a : α} (n : x≠a) (d : α → Nat) (i j : Bool) :
    pay x a d i j x=d x+i.toNat := by
  cases i <;> cases j <;> simp [pay,raiseAt,n]

theorem passage (x : α) (s : List α) {a : α} (h : (x::s).Nodup)
    (e : (x::s).getLast?=some a) (d : α → Nat) (i j : Bool) :
    coefficient (x::s) (links (x::s)) (pay x a d i j) = bit (walk ((x::s).map d) i j) := by
  induction s generalizing x i with
  | nil =>
    simp at e
    subst a
    cases i <;> cases j <;>
      simp [coefficient,links,pay,raiseAt,bit,walk] <;>
      split <;> split <;> first | rfl | omega
  | cons y s ih =>
    obtain ⟨n,v⟩ := List.nodup_cons.mp h
    change (y::s).getLast?=some a at e
    have na : x≠a := fun h => n (h.symm ▸ List.mem_of_getLast? e)
    have off : ∀ t : Bool,
        coefficient (y::s) (links (y::s))
          (if t then raiseAt y (pay x a d i j) else pay x a d i j) =
          bit (walk ((y::s).map d) t j) := by
      intro t
      rw [← ih y v e t]
      cases t <;> cases i <;> simp only [pay,↓reduceIte,Bool.false_eq_true]
      · rw [off_grid _ _ n]
      rw [raise_swap y x,off_grid _ _ n]
    rw [peel_link n,pay_at na,List.map_cons,step,← off false,← off true]
    rfl

def rim (x a : α) (s : List α) := [a,x] :: links (x::s)

omit [DecidableEq α] in
theorem rim_size (x a : α) (s : List α) :
    (rim x a s).length=(x::s).length := by simp [rim,links_length]

omit [DecidableEq α] in
theorem uses_rim {x a : α} {s : List α} (e : (x::s).getLast?=some a) :
    used (x::s) (rim x a s) := by
  intro v m i w
  rcases List.mem_cons.mp m with rfl|m
  · simp at w
    rcases w with rfl|rfl
    · exact List.mem_of_getLast? e
    exact List.mem_cons_self
  exact uses_links _ _ m _ w

def trace (u : List Nat) := bit (walk u false false) + bit (walk u true true)

theorem trace_eq {x a : α} {s : List α} (h : (x::s).Nodup)
    (e : (x::s).getLast?=some a) (d : α → Nat) :
    coefficient (x::s) (rim x a s) d = trace ((x::s).map d) := by
  rw [rim,expand_two,trace,← passage _ _ h e,← passage _ _ h e]
  rfl

theorem closed_trace {x a : α} {s : List α} (h : (x::s).Nodup)
    (e : (x::s).getLast?=some a) (d : α → Nat)
    (b : timesUsed (x::s) d=(x::s).length) :
    doubled (x::s) (rim x a s) d = trace ((x::s).map d) := by
  rw [closed_coefficient _ h _ (uses_rim e) _ (by rw [degreeZero,b,rim_size];omega),
    trace_eq h e]

end Xinghan.Marked.Wheel
