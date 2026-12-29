import FifteenRecallArchives

/-!
不复位，按“直、直、直、斜”循环。第 0 次先读现在，只记回家与否。4n−1 次观察可确定原状态。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

/-- A probe names the only possible class giving "yes". -/
def key (n : Nat) (t : History) :=
  4*(sl t % n) + (2*(sl t % n) + st t + 3*sl t)%4

theorem singleton (p : 0<n) : Home n (t++w) ↔ address n w = key n t := by
  rw [finish_formula p]
  have z : (goal n w).2 = ((goal n w).1 + (clock n w).2)%4 := rfl
  unfold address key
  omega

/-- Straight three times, then slant. Newest step comes first. -/
def tour : Nat → History
  | 0 => []
  | i+1 => decide (i%4=3)::tour i

@[simp]
theorem duration (i : Nat) : (tour i).length=i := by
  induction i <;> simp [tour, *]

theorem ticks (i : Nat) : sl (tour i)=i/4 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold sl at *
    rw [tour]
    by_cases e : i%4=3 <;> simp [e,ih] <;> omega

theorem pointer (h : i<4*n) : key n (tour i)=i := by
  have a := counts (tour i)
  rw [ticks,duration] at a
  rw [key,ticks,Nat.mod_eq_of_lt (show i/4<n by omega)]
  omega

theorem scan (h : i<4*n) :
    Home n (tour i ++ w) ↔ address n w=i := by
  rw [singleton (by omega : 0<n),pointer h]

def Knows (n : Nat) (query : List History) :=
  ∀ w v, (∀ t ∈ query, Home n (t++w) ↔ Home n (t++v)) → Same n w v

def rounds (n : Nat) := (List.range (4*n-1)).map tour

theorem upper (p : 0<n) : Knows n (rounds n) := by
  intro w v e
  rw [addr_eq p]
  have g (i : Nat) (h : i<4*n-1) : address n w=i ↔ address n v=i := by
    rw [←scan (by omega : i<4*n),←scan (by omega : i<4*n)]
    exact e _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)
  have a := addr_safe p w
  have b := addr_safe p v
  by_cases c : address n w<4*n-1
  · exact ((g _ c).mp rfl).symm
  by_cases d : address n v<4*n-1
  · exact (g _ d).mpr rfl
  omega

theorem num_tests (n : Nat) : (rounds n).length=4*n-1 := by simp [rounds]

end Xinghan.Marked.Recall
