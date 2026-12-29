import FifteenTurnReach

/-!
十八轮若达到最小的最坏平均损失，指定的三张双路卷各有三次排在最后。这迫使镜像次数为奇数。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}

theorem thrice (h : f.length=18) (w : Safe (canvas f)) :
    ∀ i,IsPath i → wait5 (canvas f) i=3 := by
  have s : span (canvas f)=18 := by simp [span,canvas,h]
  have u (j : Nat) (a : IsPath j) : wait5 (canvas f) j≤3 := by
    have := bounded (canvas f) j
    have := (tied (valid_chart _) w).1 j a
    omega
  have z := (totals f).2.2
  unfold chains at z
  have := u 6 (by simp [IsPath])
  have := u 13 (by simp [IsPath])
  have := u 21 (by simp [IsPath])
  have := u 24 (by simp [IsPath])
  have := u 25 (by simp [IsPath])
  have := u 27 (by simp [IsPath])
  intro i a
  simp [IsPath] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem odd_eighteen (h : f.length=18) (w : Safe (canvas f)) :
    gauge (canvas f)=135 ∧ (f.filter (fun s => !(upright s))).length%2=1 := by
  have s : span (canvas f)=18 := by simp [span,canvas,h]
  have := (tied (valid_chart _) w).2 0 (by simp [IsGroup])
  have := (tied (valid_chart _) w).2 3 (by simp [IsGroup])
  have := (tied (valid_chart _) w).2 15 (by simp [IsGroup])
  have := thrice h w 6 (by simp [IsPath])
  have := thrice h w 27 (by simp [IsPath])
  have := thrice h w 13 (by simp [IsPath])
  have q : gauge (canvas f)=135 := by unfold gauge;omega
  have m := parity f
  rw [q] at m
  exact ⟨q,by omega⟩

theorem forbidden (h : rightHanded f) (w : Safe (canvas f)) : f.length≠18 := by
  intro a
  have y := (odd_eighteen a w).2
  have r : (f.filter (fun s => !(upright s)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro s m
    obtain ⟨p,b⟩ := List.mem_filter.mp m
    simp [h s p] at b
  rw [r] at y
  contradiction

theorem belongs_band (v : Band L) (w : Band R) : Band (L++R) := by
  have h : span (L++R)=span L+span R := by simp [span]
  constructor
  · simp only [bill,List.map_append,List.sum_append,h]
    rw [← bill,← bill,v.1,w.1,Int.mul_add]
  intro i a
  have t := v.2 _ a
  have s := w.2 _ a
  have z : due (L++R) i=due L i+due R i := by simp [due]
  rw [h,z]
  constructor
  · omega
  constructor
  · omega
  intro p
  have := t.2.2 p
  have := s.2.2 p
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
