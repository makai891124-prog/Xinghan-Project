import FifteenMeanSkip

/-!
先问零、一、六、九号。三对相对面都不同的指定模式有六份记忆，均可省掉第五问。所有单点回答总共只需三百九十九问。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

def divide := [rim 0,rim 1,rim 6,rim 9]
def extended := divide++[rim 3]

theorem roads : Connected extended := by
  have a : Reach extended (.a,false) (.z,false) := .step (rim 1) (by simp [extended,divide])
  have b : Reach extended (.a,false) (.z,true) := .step (rim 3) (by simp [extended,divide])
  have h (v : Face) : Reach extended (.a,false) v := by
    rcases v with ⟨i,t⟩
    cases i <;> cases t
    · exact a
    · exact b
    · exact .stay _
    · exact .append b (.back (.step (rim 9) (by simp [extended,divide])))
    · exact .back (.step (rim 0) (by simp [extended,divide]))
    exact .append b (.step (rim 6) (by simp [extended,divide]))
  exact fun v w => .append (.back (h _)) (h _)

def shortRun := saveLast (Faces.along divide) (wire 3)

theorem relay_one : Single shortRun := by
  refine only_single ?_ rfl
  intro p a
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp a
  exact (face_question _).1

theorem relayed : Relays shortRun := resume (l:=divide) (e:=rim 3) roads

def six := diagonal (fun _ => false)

theorem sleeping : Silent six divide := by
  intro e i
  simp [divide] at i
  rcases i with rfl|rfl|rfl|rfl <;> rfl

theorem sleep_log (i : people six x=true) :
    true∉execute (fill x) (fixed (Faces.along divide)) := by
  intro h
  rw [fixed_steps] at h
  obtain ⟨p,v,y⟩ := List.mem_map.mp h
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp v
  rw [real_read,saved,edge_read e (lives.mp i),sleeping e m] at y
  cases y

theorem capped (x : State) :
    minutes shortRun x+yes (people six x)≤basic x := by
  by_cases h : people six x=true
  · have t := (lives.mp h).1
    rw [minutes,shortRun,shortcut,ite_eq_right (sleep_log h),fixed_steps,List.length_map,h]
    simp [basic,t,Faces.along,divide,yes]
  rw [Bool.eq_false_iff.mpr h]
  by_cases t : x.total=.b
  · simp only [minutes,t,basic,ite_true,shortRun,shortcut]
    split <;> simp [fixed_steps,Faces.along,divide,yes]
  simp [basic,minutes,t,yes]

theorem saved_six : total shortRun=399 := by
  have i := relay_min relay_one relayed
  have h : total shortRun + cards (people six) ≤ all basic := by
    rw [total,cards,← all_add]
    exact all_step capped
  rw [standard,six,six_people] at h
  omega

end Xinghan.Marked.Listen.Hear.Mean
