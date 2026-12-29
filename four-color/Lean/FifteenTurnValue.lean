import FifteenTurnForesight
import FifteenTurnLamps

/-!
最小的最坏平均额外费用恰为九问的一半。下界不要求轮表由同一坐标架旋转而来。固定问序时恰为八问。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def Challenge (L : Cycle) :=
  ∃ i<31,∃ j<31,∃ r,Good r ∧ span L*(2*charge r i j+9)≤2*feeAt L i j

theorem unguarded (h : Valid L) : Challenge L := by
  apply Classical.byContradiction
  intro risk
  have gap (i j : Nat) (a : IsPath i) (b : IsGroup j) :
      2*feeAt L i j<span L*287 := by
    obtain ⟨r,u,g⟩ := knows a (group_bound b) (different a b)
    apply Int.lt_of_not_ge
    intro t
    exact risk ⟨i,path_bound a,j,group_bound b,r,u,by rw [g]; exact t⟩
  have := gapCycle h
  have := gap 6 0 (by simp [IsPath]) (by simp [IsGroup])
  have := gap 13 1 (by simp [IsPath]) (by simp [IsGroup])
  have := gap 21 3 (by simp [IsPath]) (by simp [IsGroup])
  have := gap 24 7 (by simp [IsPath]) (by simp [IsGroup])
  have := gap 25 15 (by simp [IsPath]) (by simp [IsGroup])
  have := gap 27 30 (by simp [IsPath]) (by simp [IsGroup])
  omega

theorem no_strict (h : Valid L) : ¬Tight L := by
  obtain ⟨i,u,j,v,r,g,a⟩ := unguarded h
  exact fun t => Int.not_lt.mpr a (t i u j v r g)

theorem minimax :
    (∀ L,Valid L → Challenge L) ∧
    (Valid (canvas mirrorSix) ∧ Safe (canvas mirrorSix)) ∧
    (Valid (canvas halfTurn) ∧ Safe (canvas halfTurn)) ∧
    (Valid (canvas ring) ∧ Safe (canvas ring)) :=
  ⟨fun _ => unguarded,⟨valid_chart _,quality (tariff _) products.1⟩,
    ⟨valid_chart _,quality (tariff _) products.2.1⟩,
    ⟨valid_chart _,quality (tariff _) products.2.2⟩⟩

theorem fixed_best : ∃ l,Good l ∧ ∀ i j r,Good r → charge l i j≤charge r i j+8 := by
  let f : Frame := ⟨.z,false,true,false,false⟩
  refine ⟨chart f,real_frame _,?_⟩
  intro i j r h
  have := variable_floor h i j
  have := scope (chart f) i
  have := scope (chart f) j
  rw [charge,cost_frame]
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
