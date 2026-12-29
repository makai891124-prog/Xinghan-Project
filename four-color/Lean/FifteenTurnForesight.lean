import FifteenTurnFrameFee

/-!
任一有序五问都有第一问就亮的双路卷和第五问才亮的卷。在这两组之间移走一人，预知变化可以省至少八问。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

theorem path_bound (a : IsPath i) : i<31 := by
  simp [IsPath] at a
  omega

theorem group_bound (a : IsGroup i) : i<31 := by
  simp [IsGroup] at a
  omega

theorem different (a : IsPath i) (b : IsGroup j) : i≠j := by
  simp [IsPath,IsGroup] at a b
  omega

def beforehand : Bool :=
  [6,13,21,24,25,27].all fun i =>
    (List.range 31).all fun j => decide (i=j) ||
      ring.any (fun s => decide (steps (chart s) i=5 ∧ steps (chart s) j=1))

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 5000 in
theorem switchboard : beforehand=true := by decide +kernel

theorem knows (a : IsPath i) (b : j<31) (d : i≠j) : ∃ r,Good r ∧ charge r i j=139 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp switchboard i a) j (List.mem_range.mpr b)
  have t := (Bool.or_eq_true_iff.mp h).resolve_left (by simp [d])
  obtain ⟨s,_,z⟩ := List.any_eq_true.mp t
  obtain ⟨x,y⟩ := of_decide_eq_true z
  exact ⟨_,real_frame s,by rw [charge,cost_frame,x,y];rfl⟩

theorem early (e : Border) (l : Path) : ∃ i,IsPath i ∧ steps (e::l) i=1 := by
  have h : ∃ i,IsPath i ∧ e.read (faceAt i)=true := by
    apply Classical.byContradiction
    intro k
    have d (i : Nat) (a : IsPath i) : dotRow i [e]=1 := by
      have g : e.read (faceAt i)=false := Bool.eq_false_iff.mpr (fun v => k ⟨i,a,v⟩)
      simp [dotRow,dark,g]
    have q := (first_line e).2
    simp only [chainCount,chains,d 6 (by unfold IsPath; decide),d 13 (by unfold IsPath; decide),d 21 (by unfold IsPath; decide),
      d 24 (by unfold IsPath; decide),d 25 (by unfold IsPath; decide),d 27 (by unfold IsPath; decide)] at q
    omega
  obtain ⟨i,v,g⟩ := h
  exact ⟨i,v,by simp [steps,dotRow,dark,g]⟩

theorem end_of_queue (l : Path) : ∃ j<31,steps l j=5 := by
  have c : ¬Connected (l.take 4) := by
    intro t
    have := Faces.five t
    simp at this
    omega
  obtain ⟨F,k,q⟩ := Faces.cut c
  obtain ⟨x,t⟩ := (detected F).mpr q
  obtain ⟨j,u,h⟩ := reached x t.1
  have d (n : Nat) (p : n≤4) : dotRow j (l.take n)=1 := by
    have m : Silent (faceAt j) (l.take n) := by
      intro e a
      rw [← h,← edge_read e (displays t.1),edge_read e t]
      apply k e
      have y : (l.take 4).take n=l.take n := by simp [List.take_take,Nat.min_eq_left p]
      exact List.mem_of_mem_take (by rwa [y] : e∈(l.take 4).take n)
    rw [dotRow,dark_iff.mpr m];rfl
  exact ⟨j,u,by rw [steps,d 1 (by decide),d 2 (by decide),d 3 (by decide),d 4 (by decide)];rfl⟩

theorem fixed_loss (u : Good l) :
    ∃ i<31,∃ j<31,∃ r,Good r ∧ charge r i j+8≤charge l i j := by
  have k := u.1
  cases l with
  | nil => simp at k
  | cons e l =>
    obtain ⟨i,x,t⟩ := early e l
    obtain ⟨j,y,d⟩ := end_of_queue (e::l)
    have z : i≠j := by rintro rfl;omega
    obtain ⟨r,f,p⟩ := knows x y z
    have := Census.floor u.2
    refine ⟨i,path_bound x,j,y,r,f,?_⟩
    rw [p,charge,t,d]
    omega

end Xinghan.Marked.Listen.Hear.Census.Turn
