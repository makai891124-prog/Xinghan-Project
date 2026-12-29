import FifteenNeedleRings
import FifteenCapacity

/-!
把纬线命令当作一段可拼接的历史。第一格记后退的列数，第二格记旋转量。用“现在两格都复原了吗”作为单比特观察。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

/-- The most recent step is stored at the head. true = slant, false = straight. -/
def sl (w : List Bool) := w.count true
def st (w : List Bool) := w.count false

def clock (n : Nat) (w : List Bool) := (sl w % n,(sl w + 3*st w)%4)
def plus (n : Nat) (a b : Nat × Nat) := ((a.1+b.1)%n,(a.2+b.2)%4)

def Home (n : Nat) (w : List Bool) := clock n w = (0,0)

def Same (n : Nat) (w v : List Bool) :=
  ∀ t, Home n (t++w) ↔ Home n (t++v)

theorem counts (w : List Bool) : sl w + st w = w.length := by
  unfold sl st
  induction w with
  | nil => rfl
  | cons h t ih => cases h <;> simp <;> omega

theorem clock_join (n : Nat) (w v : List Bool) :
    clock n (w++v) = plus n (clock n w) (clock n v) := by
  simp only [clock,plus,sl,st,List.count_append,Prod.mk.injEq]
  exact ⟨Nat.add_mod _ _ _,by omega⟩

theorem joined (e : clock n w = clock n v) (t : List Bool) :
    clock n (t++w) = clock n (t++v) := by rw [clock_join,clock_join,e]

theorem observable (e : clock n w = clock n v) : Same n w v := by
  intro t
  rw [Home,Home,joined e]

def word (i j : Nat) := List.replicate j false ++ List.replicate i true

@[simp]
theorem word_len (i j : Nat) : (word i j).length = i+j := by simp [word,Nat.add_comm]

@[simp]
theorem word_s (i j : Nat) : sl (word i j) = i := by simp [sl,word,List.count_replicate]

@[simp]
theorem word_t (i j : Nat) : st (word i j) = j := by simp [st,word,List.count_replicate]

end Xinghan.Marked.Recall
