import FifteenCompassReview

/-!
最少项数同为一，具体回返读数却不同。另一个提案保留所有回返读数，却改变某格原始求值。验收以预先选定的任务为准。
-/
namespace Xinghan.Marked.Compass

open Exchange Exchange.Sixteen DASMobius DAS.TCOP.Governance

theorem panel_data {w v : Nat → Nat → Bool}
    (k : ∀ i ∈ panel, ∀ j ∈ panel, w i j = v i j) : SameTours panel w v :=
  all_tours ⟨fun _ => false,fun i m j n => by simp [reframe,k i m j n]⟩

theorem model_size (z : Bool) : (save 2 panel (model z)).length = 1 := by
  cases z <;> decide

theorem each_one {r : Nat} (h : r ∈ panel) :
    (save r panel first).length = 1 ∧ (save r panel other).length = 1 := by
  have t : 2 ∈ panel := by decide
  rw [independent fa h t,independent fb h t,compare fa (model_alt false) t (panel_data left_model),
    compare fb (model_alt true) t (panel_data right_model)]
  exact ⟨model_size _,model_size _⟩

theorem keep_loop : Tracks .tours panel other (turn other 2) :=
  all_tours (aligned_turn fb _ _)

theorem lose_entry : ¬ Tracks .raw panel other (turn other 2) := by
  intro h
  have z : other 2 3 = turn other 2 2 3 := h 2 (by decide) 3 (by decide)
  rw [center_zero fb,right_model 2 (by decide) 3 (by decide)] at z
  contradiction

theorem red_light (base : Nat) (curr z : AgentState) :
    decideStep .tours panel 2 first other base curr z = curr ∧
    decideStep .raw panel 2 other (turn other 2) base curr z = curr :=
  ⟨refuse (task := .tours) fa fb (by decide) distinct_tours _ _ _,
   refuse fb (turn_alt fb _) (by decide) lose_entry _ _ _⟩

theorem green_light :
    decideStep .tours panel 2 other (turn other 2) 1
      ⟨1,5,1,0,0⟩ ⟨2,6,1,1,0⟩ = ⟨2,6,1,1,0⟩ := by
  have ok : examine .tours panel 2 other (turn other 2) = true :=
    (test_iff fb (turn_alt fb _) (by decide)).mpr keep_loop
  simp only [decideStep,review,ok,↓reduceIte]
  rfl

end Xinghan.Marked.Compass
