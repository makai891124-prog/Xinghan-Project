import FifteenTurnBinding

/-!
一张双路卷全灭的边只有两条三点路上的四条。指定用哪条开始，纯旋转给出一种次序。翻转第三轴交换最后两个尚未问的边。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def slot (s : Frame) (i : Nat) := (chart s).getD i (rim 0)
def reflect (s : Frame) : Frame := {s with w := !s.w}

theorem front_four (s : Frame) :
    (chart s).take 4=[slot s 0,slot s 1,slot s 2,slot s 3] ∧
    (chart (reflect s)).take 4=[slot s 0,slot s 1,slot s 3,slot s 2] := by
  obtain ⟨p,t,u,v,w⟩ := s
  cases t <;> cases w <;> exact ⟨rfl,rfl⟩

theorem other_axis (s : Frame) :
    (slot s 0).arm≠(slot s 2).arm ∧ (slot s 0).arm≠(slot s 3).arm := by
  obtain ⟨p,t,u,v,w⟩ := s
  cases t <;> cases p <;> simp [slot,chart, List.getD,Faces.turn]

def inside (s : Frame) (i : Nat) := (List.range 12).all fun j =>
  (rim j).read (faceAt i) || decide (rim j∈(chart s).take 4)

def covers (i : Nat) (e : Border) := ring.any fun s =>
  decide (slot s 0=e) && inside s i

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5600 in
theorem four_shores :
    [6,13,21,24,25,27].all (fun i => (List.range 12).all fun j =>
      (rim j).read (faceAt i) || covers i (rim j))=true := by decide +kernel

theorem four_edges (x : IsPath i) (y : e.read (faceAt i)=false) :
    ∃ s,slot s 0=e ∧ ∀ t : Border,t.read (faceAt i)=false → t∈(chart s).take 4 := by
  have address (t : Border) : loc t<12 ∧ rim (loc t)=t := by
    obtain ⟨r,u,v⟩ := t
    cases r <;> cases u <;> cases v <;> decide
  have z := List.all_eq_true.mp (List.all_eq_true.mp four_shores i x) (loc e)
    (List.mem_range.mpr (address e).1)
  rw [(address e).2,y,Bool.false_or] at z
  obtain ⟨s,_,h⟩ := List.any_eq_true.mp z
  obtain ⟨w,k⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨s,of_decide_eq_true w,?_⟩
  intro t v
  have a := List.all_eq_true.mp k (loc t) (List.mem_range.mpr (address t).1)
  rw [(address t).2,v,Bool.false_or] at a
  exact of_decide_eq_true a


theorem forced (h : Good l) (q : TightPrice l) :
    ∃ s,Shares l (chart s) := by
  have r := h.1
  match l with
  | [e,t,a,b,c] =>
    obtain ⟨u,v,i,z,w⟩ := final_path h q
    obtain ⟨s,p,k⟩ := four_edges z (w e (by simp))
    rw [(front_four s).1,p] at k
    have t1 := k t (w _ (by simp))
    have a1 := k a (w _ (by simp))
    have b1 := k b (w _ (by simp))
    obtain ⟨x,y⟩ := other_axis s
    rw [p] at x y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t1 a1 b1
    have d : t=slot s 1 := by
      rcases t1 with rfl|j|rfl|rfl
      · exact (v rfl).elim
      · exact j
      · exact (x u).elim
      · exact (y u).elim
    rw [← d] at a1 b1
    have a2 : a=slot s 2 ∨ a=slot s 3 := by
      rcases a1 with g|g|m
      · have := shorter (r:=[e,t,b,c]) h.2 (by simp [List.subset_def,g])
        simp at this
      · have := shorter (r:=[e,t,b,c]) h.2 (by simp [List.subset_def,g])
        simp at this
      exact m
    have b2 : b=slot s 2 ∨ b=slot s 3 := by
      rcases b1 with g|g|m
      · have := shorter (r:=[e,t,a,c]) h.2 (by simp [List.subset_def,g])
        simp at this
      · have := shorter (r:=[e,t,a,c]) h.2 (by simp [List.subset_def,g])
        simp at this
      exact m
    have neq : a≠b := by
      intro g
      have := shorter (r:=[e,t,b,c]) h.2 (by simp [List.subset_def,g])
      simp at this
    rcases a2 with g|g <;> rcases b2 with k|k
    · exact (neq (g.trans k.symm)).elim
    · exact ⟨s,by rw [Shares,(front_four s).1,p,d,g,k];rfl⟩
    · exact ⟨reflect s,by rw [Shares,(front_four s).2,p,d,g,k];rfl⟩
    exact (neq (g.trans k.symm)).elim
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at r

theorem necessary_form (v : Valid L) (w : Safe L) (t : l∈L) :
    ∃ s,Shares l (chart s) := forced (v _ t) (each_exact v (sharp_sum v w) _ t)

end Xinghan.Marked.Listen.Hear.Census.Turn
