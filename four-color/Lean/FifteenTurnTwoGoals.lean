import FifteenTurnSeasons

/-!
双重目标的最短等权轮表。其一在静态但事先未知的一人变化下比较费用，其二在至多 n 次段间变化下排除从未出现过的静态整数解释。两个量词分别成立。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def Both (b : Bool) (n : Nat) (f : List Frame) :=
  Permit b f ∧ Safe (canvas f) ∧ ∀ X,Window.Protects 0 n X (canvas f)

theorem requires {b : Bool} (q : Both b n f) : count b n≤f.length := by
  have rounds := enough (n:=n)
    (fun X => Window.observed.mpr (q.2.2 X)) (fits f)
  rw [canvas,List.length_map] at rounds
  have w := multiple (valid_chart _) q.2.1
  rw [canvas,List.length_map] at w
  unfold count
  split
  next h =>
    have e := forbidden (q.1 h.1) q.2.1
    have := h.2
    omega
  omega

theorem dual_control (b : Bool) (n : Nat) :
    Both b n (schedule b n) ∧ (schedule b n).length=count b n ∧
      (∀ f,Both b n f → count b n≤f.length) := by
  obtain ⟨a,p,v,w,_⟩ := works b n
  exact ⟨⟨p,band_safe v,fun X => Window.observed.mp (w X)⟩,a,fun _ h => requires h⟩

theorem sharp (b : Bool) (n : Nat) :
    let f := schedule b n
    Valid (canvas f) ∧ Both b n f ∧ (∀ g,Both b n g → f.length≤g.length) ∧
    bill (canvas f)=143*(count b n:Int) ∧
    ∀ k m,Robust (canvas f) k m := by
  obtain ⟨h,c,t⟩ := dual_control b n
  have v := valid_chart (schedule b n)
  exact ⟨v,h,fun g p => by rw [c];exact t g p,
    by rw [tariff,span,canvas,List.length_map,c],stable v h.2.1⟩

theorem first_values :
  [count false 0,count false 1,count false 2,count false 3,count false 4,count false 5]=
    [12,18,30,36,42,54] ∧
  [count true 0,count true 1,count true 2,count true 3,count true 4,count true 5]=
    [12,24,30,36,42,54] := by decide

end Xinghan.Marked.Listen.Hear.Census.Turn
