import FifteenTurnSight

/-!
取到最优要求轮表中每一路都取等。至少有一张双路卷到第四问仍全灭，且前两问同轴、不同边。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def TightPrice (l : Path) := 6*price l+Spread l=861
def Shares (l r : Path) := l.take 4=r.take 4

theorem sharp_sum (v : Valid L) (h : Safe L) : faceCost L=861*span L := by
  obtain ⟨p,a,b⟩ := rigid v h
  rw [faceCost,p,a,b]
  omega

theorem each_exact (v : Valid L) (h : faceCost L=861*span L) :
    ∀ l∈L,TightPrice l := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have u : Valid L := fun _ a => v _ (List.mem_cons_of_mem _ a)
    have j := anchor (v _ List.mem_cons_self)
    have t : 861*span L≤faceCost L := accumulated u
    rw [splits,show span (e::L)=span L+1 by simp [span]] at h
    intro l a
    rcases List.mem_cons.mp a with rfl|m
    · unfold TightPrice;omega
    exact ih u (by omega) _ m

theorem final_path (h : Good [e,t,a,b,c]) (q : TightPrice [e,t,a,b,c]) :
    e.arm=t.arm ∧ e≠t ∧ ∃ i,IsPath i ∧ Silent (faceAt i) [e,t,a,b] := by
  obtain ⟨p,_,s⟩ := profile h q
  have w := scarce h.2 (by omega)
  obtain ⟨m,j,f,_⟩ := near w
  refine ⟨m,fun r => f (by rw [r]),?_⟩
  have k : chains (steps [e,t,a,b,c])=6+chainCount [e]+chainCount [e,t]+
      chainCount [e,t,a]+chainCount [e,t,a,b] := by
    simp only [steps,chains,chainCount,List.take_succ_cons,List.take_zero]
    omega
  have a1 := (first_line e).2
  have a2 := (small_start w).2
  have a3 : chainCount [e,t,a]≤chainCount [e,t] := decreasing [e,t] [a]
  have r : 0<chainCount [e,t,a,b] := by omega
  apply Classical.byContradiction
  intro no
  have z (i : Nat) (u : IsPath i) : dotRow i [e,t,a,b]=0 := by
    have b1 : dark [e,t,a,b] i=false := Bool.eq_false_iff.mpr (fun x => no ⟨i,u,dark_iff.mp x⟩)
    rw [dotRow,b1];rfl
  simp only [chainCount,chains,z 6 (by simp [IsPath]),
    z 13 (by simp [IsPath]),
    z 21 (by simp [IsPath]),
    z 24 (by simp [IsPath]),
    z 25 (by simp [IsPath]),
    z 27 (by simp [IsPath])] at r
  omega

theorem shorter (h : Connected l) (u : l ⊆ r) : 5≤r.length := by
  have y := exact_hit.mpr h
  apply Faces.five
  apply exact_hit.mp
  intro x d
  obtain ⟨t,a,b⟩ := y x d
  exact ⟨t,u a,b⟩

end Xinghan.Marked.Listen.Hear.Census.Turn
