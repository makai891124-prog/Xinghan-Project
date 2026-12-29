import FifteenAtEdge

/-!
只提取每个变量恰好两次的系数。若剩下的式子不再含某一轴，就能当场核对它。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type}

def links : List α → List (List α)
  | x::y::s => [x,y] :: links (y::s)
  | _ => []

theorem uses_links (s : List α) : used s (links s) := by
  induction s with
  | nil => simp [used,links]
  | cons x s ih =>
    cases s with
    | nil => simp [used,links]
    | cons y t =>
      intro v m i h
      rw [links] at m
      rcases List.mem_cons.mp m with rfl|m
      · simp at h; rcases h with rfl|rfl <;> simp
      exact List.mem_cons_of_mem x (ih _ m _ h)

theorem links_length (s : List α) : (links s).length=s.length-1 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y t => rw [links,List.length_cons,ih]; simp

variable [DecidableEq α]

theorem raise_eq (x : α) (d : α → Nat) : raiseAt x d x=d x+1 := by simp [raiseAt]

theorem raise_other {x y : α} (n : x ≠ y) (d : α → Nat) :
    raiseAt y d x=d x := by simp [raiseAt,n]

theorem raise_swap (x y : α) (d : α → Nat) :
    raiseAt x (raiseAt y d)=raiseAt y (raiseAt x d) := by
  funext z
  simp only [raiseAt]
  split <;> split <;> rfl

theorem off_grid (s : List α) (ls : List (List α)) {x : α} (a : x ∉ s)
    (d : α → Nat) : coefficient s ls (raiseAt x d)=coefficient s ls d := by
  induction ls generalizing d with
  | nil =>
    have h : s.all (fun i => decide (raiseAt x d i = 2))=s.all (fun i => decide (d i = 2)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,decide_eq_true_eq]
      have b (i : α) (m : i∈s) := raise_other (show i≠x from fun e => a (e ▸ m)) d
      exact ⟨fun l i m => (b i m).symm.trans (l i m),fun l i m => (b i m).trans (l i m)⟩
    simp only [coefficient,h]
  | cons v ls ih =>
    rw [coefficient,coefficient]
    induction v with
    | nil => rfl
    | cons i v nextv => rw [aggregate,aggregate,nextv,raise_swap i x,ih]

theorem peel {s : List α} {ls : List (List α)} {x : α} (a : x∉s) (u : used s ls)
    (d : α → Nat) :
    coefficient (x::s) ls d = if d x=2 then coefficient s ls d else 0 := by
  induction ls generalizing d with
  | nil => by_cases h : d x=2 <;> simp [coefficient,h]
  | cons v ls ih =>
    have b := ih (fun w m => u w (List.mem_cons_of_mem _ m))
    rw [coefficient,coefficient]
    have l : ∀ i ∈ v, x≠i := fun i m e => a (e.symm ▸ u v List.mem_cons_self i m)
    split
    next h =>
      apply aggregate_ext
      intro i m
      rw [b,raise_other (l i m),ite_eq_left h]
    next h =>
      clear u
      induction v with
      | nil => rfl
      | cons i v ihv =>
        rw [aggregate,b,raise_other (l i List.mem_cons_self),ite_eq_right h,zero_add]
        exact ihv (fun w m => l _ (List.mem_cons_of_mem _ m))

theorem expand_two (x y : α) (s : List α) (ls : List (List α)) (d : α → Nat) :
    coefficient s ([x,y]::ls) d =
    coefficient s ls (raiseAt x d)+coefficient s ls (raiseAt y d) := by
  rw [coefficient,aggregate,aggregate,aggregate,add0]

theorem peel_link {x y : α} {s : List α} (a : x∉y::s) (d : α → Nat) :
    coefficient (x::y::s) (links (x::y::s)) d =
    (if d x=1 then coefficient (y::s) (links (y::s)) d else 0) +
    (if d x=2 then coefficient (y::s) (links (y::s)) (raiseAt y d) else 0) := by
  have n : x≠y := fun h => a (by rw [h];simp)
  rw [links,expand_two,peel a (uses_links _),peel a (uses_links _),
    raise_eq,raise_other n,off_grid _ _ a]
  simp

end Xinghan.Marked.Wheel
