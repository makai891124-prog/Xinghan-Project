import FifteenMeanFree

/-!
按一直听到灭的路数人。第三次全灭和第四次全灭后，留下的人数之和至少为七。第三次后若恰有五人，就不能同时把下一次全灭的人数压到一。
-/
namespace Xinghan.Marked.Listen.Hear.Mean

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}

theorem last_one (u : l.length≤4) : 1≤cards (remain l) := by
  have k : ¬Connected l := fun t => (by have := Faces.five t;omega)
  obtain ⟨F,p,q⟩ := Faces.cut k
  obtain ⟨x,i⟩ := (detected F).mpr q
  exact positive (behind p x (lives.mpr i))

theorem both_steps (u : l.length=3) (e : Border) :
    7≤cards (remain l)+cards (remain (e::l)) := by
  match l with
  | [a,t,r] =>
    have i := at_three a t r
    obtain ⟨cost,slot⟩ := face_question e
    have y := (triple_ask a t r).2 _ cost
    rw [add_single slot]
    rcases y with m|m
    · have := pack_big m; omega
    have j := tied_size m
    have k := last_one (l:=[e,a,t,r]) (by simp)
    rw [add_single slot] at k
    have := divided (remain [a,t,r]) (shape (wire (loc e)))
    omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at u

def dimmed (l : List Probe) : Event :=
  fun x => decide (x.total=.b) && (l.all fun p => !(lamp (shape p) x))

theorem waits : dimmed U x=true ↔ x.total=.b ∧
    ∀ p∈U,lamp (shape p) x=false := by
  simp [dimmed,List.all_eq_true]

theorem dim_cons (U : List Probe) (p : Probe) :
    dimmed (p::U)=branch (dimmed U) (shape p) false := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [waits,branch,Bool.and_eq_true,decide_eq_true_eq,List.forall_mem_cons]
  grind

theorem dim_append (U : List Probe) (p : Probe) :
    dimmed (U++[p])=dimmed (p::U) := by
  funext x
  simp [dimmed,Bool.and_comm]

theorem dim_face (l : List Border) : dimmed (Faces.along l)=remain l := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [waits,left_in,Faces.along,List.forall_mem_map,(face_question _).2]

theorem dim_list (h : ∀ p∈U,fee p=1) :
    ∃ l : List Border,l.length=U.length ∧ remain l=dimmed U := by
  induction U with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p U ih =>
    obtain ⟨e,y⟩ := Faces.one (h p List.mem_cons_self)
    obtain ⟨l,i,t⟩ := ih (fun q hq => h _ (List.mem_cons_of_mem _ hq))
    exact ⟨e::l,by simp [i],by rw [add_single y,dim_cons,t]⟩

theorem next_two (u : U.length=3) (h : ∀ p∈U,fee p=1) (i : fee p=1) :
    7≤cards (dimmed U)+cards (dimmed (U++[p])) := by
  obtain ⟨e,y⟩ := Faces.one i
  obtain ⟨l,k,t⟩ := dim_list h
  rw [dim_append,dim_cons,← t,← add_single y]
  exact both_steps (k.trans u) _

end Xinghan.Marked.Listen.Hear.Mean
