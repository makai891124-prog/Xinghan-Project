import FifteenTurnEquality

/-!
达到最优时，两组各自内部被迫同价。双路卷总问数恰为十一乘轮数再除六，故轮数是六的倍数。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}

def wait5 (L : Cycle) (i : Nat) := (L.map (fun l => late l i)).sum

theorem totals (f : List Frame) :
    singles (due (canvas f))=14*span (canvas f) ∧
    chains (due (canvas f))=11*span (canvas f) ∧
    chains (wait5 (canvas f))=span (canvas f) := by
  induction f with
  | nil => decide
  | cons s f ih =>
    have h := account s
    simp only [canvas,singles,chains,wait5,span,due,List.length_cons,List.length_map,
      List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_one] at h ih ⊢
    omega

theorem halfgap (v : Valid L) (w : Safe L) (a : IsPath i) (b : IsGroup j) :
    2*(due L j-due L i)≤span L := by
  have m := stress w a b
  rw [feeAt,(rigid v w).1] at m
  omega

theorem later (v : Valid L) (w : Safe L) (a : IsPath i) :
    11*span L≤6*due L i := by
  have z := (rigid v w).2.1
  unfold singles at z
  have := halfgap v w a (j:=0) (by simp [IsGroup])
  have := halfgap v w a (j:=1) (by simp [IsGroup])
  have := halfgap v w a (j:=3) (by simp [IsGroup])
  have := halfgap v w a (j:=7) (by simp [IsGroup])
  have := halfgap v w a (j:=15) (by simp [IsGroup])
  have := halfgap v w a (j:=30) (by simp [IsGroup])
  omega

theorem sooner (v : Valid L) (w : Safe L) (a : IsGroup j) :
    3*due L j≤7*span L := by
  have z := (rigid v w).2.2
  unfold chains at z
  have := halfgap v w (i:=6) (by simp [IsPath]) a
  have := halfgap v w (i:=13) (by simp [IsPath]) a
  have := halfgap v w (i:=21) (by simp [IsPath]) a
  have := halfgap v w (i:=24) (by simp [IsPath]) a
  have := halfgap v w (i:=25) (by simp [IsPath]) a
  have := halfgap v w (i:=27) (by simp [IsPath]) a
  omega

theorem tied (v : Valid L) (w : Safe L) :
    (∀ i,IsPath i → 6*due L i=11*span L) ∧
    (∀ j,IsGroup j → 3*due L j=7*span L) := by
  obtain ⟨_,x,y⟩ := rigid v w
  unfold singles at x
  unfold chains at y
  constructor
  · intro i a
    have := later v w (i:=6) (by simp [IsPath])
    have := later v w (i:=13) (by simp [IsPath])
    have := later v w (i:=21) (by simp [IsPath])
    have := later v w (i:=24) (by simp [IsPath])
    have := later v w (i:=25) (by simp [IsPath])
    have := later v w (i:=27) (by simp [IsPath])
    simp [IsPath] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro j a
  have := sooner v w (j:=0) (by simp [IsGroup])
  have := sooner v w (j:=1) (by simp [IsGroup])
  have := sooner v w (j:=3) (by simp [IsGroup])
  have := sooner v w (j:=7) (by simp [IsGroup])
  have := sooner v w (j:=15) (by simp [IsGroup])
  have := sooner v w (j:=30) (by simp [IsGroup])
  simp [IsGroup] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem multiple (v : Valid L) (w : Safe L) : L.length%6=0 := by
  have u := (tied v w).1 6 (by simp [IsPath])
  rw [span] at u
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
