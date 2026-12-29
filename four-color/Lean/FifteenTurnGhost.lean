import FifteenTurnFactor
import FifteenTurnDawn
import FifteenTurnDusk

/-!
同一隐藏方向在所有坐标架上留下 84、42、18、6、0、0。除以六后都没有余数。11、4 这一行看到十九。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def ghost : Crowd :=
  fun i => [2,2,4,2,4,4,0,2,4,4,3,4,3,0,4,2,4,4,3,4,3,0,4,4,0,0,4,0,4,4,2].getD i 0

def Compatible (L : Cycle) := ∀ l∈L,∃ s : Frame,l=chart s
def addLayer (X : Crowd) (k : Nat) := plus X (scale k ghost)
def tallySteps (s : Frame) := (List.range 6).map fun n => left ghost ((chart s).take n)

theorem fits (f : List Frame) : Compatible (canvas f) := by
  intro l h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 9000000 in
theorem sixes : acrossAll (fun s => decide (tallySteps s=[84,42,18,6,0,0]))=true :=
  by decide +kernel

theorem ghost_row (s : Frame) (n : Nat) : 6 ∣ left ghost ((chart s).take n) := by
  have h : tallySteps s=[84,42,18,6,0,0] :=
    of_decide_eq_true (List.all_eq_true.mp sixes s (included s))
  rw [tallySteps,show List.range 6=[0,1,2,3,4,5] by rfl] at h
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at h
  match n with
  | 0 => rw [h.1];decide
  | 1 => rw [h.2.1];decide
  | 2 => rw [h.2.2.1];decide
  | 3 => rw [h.2.2.2.1];decide
  | 4 => rw [h.2.2.2.2.1];decide
  | n+5 =>
    have t := (real_frame s).1
    rw [List.take_of_length_le (by omega : (chart s).length≤n+5)]
    have z := h.2.2.2.2.2.1
    rw [List.take_of_length_le (Nat.le_of_eq t)] at z
    rw [z];exact Nat.dvd_zero _

theorem scaled_six (v : k*6%d=0) (h : 6 ∣ left ghost l) :
    left X l%d=left (addLayer X k) l%d := by
  obtain ⟨m,t⟩ := h
  have q : left (scale k ghost) l=k*left ghost l := expand_group ..
  rw [addLayer,join,q,t,← Nat.mul_assoc,← Nat.add_mod_mod,Nat.mul_mod,v,
    Nat.zero_mul,Nat.zero_mod,Nat.add_zero]

theorem hidden (v : k*6%d=0) (c : Compatible L) (X : Crowd) :
    Agree d L X (addLayer X k) := by
  refine ⟨scaled_six v (show 6 ∣ left ghost [] by decide +kernel),?_⟩
  intro l h n
  obtain ⟨s,rfl⟩ := c l h
  exact scaled_six v (ghost_row s n)

theorem pair_shift (v : k*6%d=0) (X : Crowd) :
    left (addLayer X k) lastTwo%d=(left X lastTwo+k)%d := by
  have q : left (scale k ghost) lastTwo=k*left ghost lastTwo := expand_group ..
  rw [addLayer,join,q,show left ghost lastTwo=19 by rfl,show k*19=k+(k*6)*3 by omega,← Nat.add_assoc]
  have w : k*6*3%d=0 := by rw [Nat.mul_mod,v,Nat.zero_mul,Nat.zero_mod]
  rw [← Nat.add_mod_mod,w,Nat.add_zero]

end Xinghan.Marked.Listen.Hear.Census.Turn
