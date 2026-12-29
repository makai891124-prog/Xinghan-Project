import FifteenTurnLens

/-!
第五问所有人见亮，第四问后只剩六个固定组之一。二十二个数加每轮第三问这一个数便足以重建并未逐人关联的整张记录。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

set_option maxRecDepth 4200 in
set_option maxHeartbeats 5500000 in
theorem end_lines : acrossAll (fun s =>
    landmarks.any (twinRow (dark ((chart s).take 4))))=true := by decide +kernel

theorem same_tally {p q : FilterRow} (t : twinRow p q=true) (v : n≤31) (X : Crowd) :
    tally X p n=tally X q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : p n=q n :=
      eq_of_beq (List.all_eq_true.mp t _ (List.mem_range.mpr (show n<31 by omega)))
    rw [tally,tally,ih (by omega),h]

theorem final_line (s : Frame) (z : shown d X Y) :
    left X ((chart s).take 4)%d=left Y ((chart s).take 4)%d := by
  obtain ⟨q,h,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp end_lines _ (included s))
  rw [left,left,same_tally e (Nat.le_refl _) X,same_tally e (Nat.le_refl _) Y]
  exact z q (List.mem_cons_of_mem _ (List.mem_append_right _ h))

theorem nothing (s : Frame) (X : Crowd) : left X (chart s)=0 := by
  have vanish (i : Nat) (u : i<31) : dark (chart s) i=false := by
    obtain ⟨x,p,g⟩ := Census.actual u
    rw [Bool.eq_false_iff]
    intro z
    have k := constant_on (real_frame s).2 (dark_iff.mp z)
    rw [← g] at k
    exact (detected _).mp ⟨_,displays p⟩ k
  have t (n : Nat) (a : n≤31) : tally X (dark (chart s)) n=0 := by
    induction n with
    | zero => rfl
    | succ m ih => simp [tally,vanish m (by omega),ih (by omega)]
  exact t _ (Nat.le_refl _)

theorem summary_all (h : Compatible L) (u : d=0 ∨ d%2=1) (t : snap L d X=snap L d Y) :
    Agree d L X Y := by
  have q : ∀ p∈summary L,tally X p 31%d=tally Y p 31%d :=
    line (s:=summary L) (f:=fun p => tally X p 31%d) (g:=fun p => tally Y p 31%d) t
  have w : shown d X Y := fun _ a => q _ (List.mem_append_left _ a)
  refine ⟨w _ List.mem_cons_self,?_⟩
  intro l a n
  obtain ⟨s,rfl⟩ := h l a
  match n with
  | 0 => exact w _ List.mem_cons_self
  | 1 => exact w _ (belongs s).1
  | 2 => exact second_line u s w
  | 3 => exact q _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,a,rfl⟩))
  | 4 => exact final_line s w
  | m+5 =>
    have f := (real_frame s).1
    rw [List.take_of_length_le (by omega : (chart s).length≤m+5),nothing,nothing]

theorem reduced_length (L : Cycle) (d : Nat) (X : Crowd) : (snap L d X).length=22+L.length := by
  rw [snap,List.length_map,summary,List.length_append,List.length_map]
  rfl

end Xinghan.Marked.Listen.Hear.Census.Turn
