import FifteenFacesFive

/-!
接回立方体上的真实加点。旧表总数除以三余二时，在一、二、三、七、十一号边各用一份副本试一点，至少一次亮。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}
variable {l : List Border} {e : Border} {v w : Face}

def Hits (l : List Probe) := ∀ d : Table, (save d).total=P.b →
  ∃ p∈l,high (askAt d p)=true

def along (l : List Border) := l.map (fun e => wire (loc e))

theorem real_read (d : Table) (e : Border) :
    high (askAt d (wire (loc e)))=lamp (label e) (save d) := by
  rw [actual,(face_question e).2]

theorem hits (l : List Border) : Hits (along l) ↔ Connected l := by
  rw [← exact_hit]
  constructor
  · intro h x m
    obtain ⟨p,r,v⟩ := h (fill x) (by rwa [saved])
    obtain ⟨e,i,rfl⟩ := List.mem_map.mp r
    rw [real_read,saved] at v
    exact ⟨e,i,v⟩
  intro h d m
  obtain ⟨e,i,v⟩ := h _ m
  exact ⟨wire (loc e),List.mem_map.mpr ⟨e,i,rfl⟩,(real_read d e).trans v⟩

theorem some_more {α : Type} (x : α) (l : List α) (p : α → Prop) :
    (∃ v∈x::l,p v) ↔ p x ∨ ∃ v∈l,p v := by
  simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

theorem lift_list (ts : List Probe) (u : ∀ p∈ts,fee p=1) :
    ∃ l : List Border,l.length=ts.length ∧
      ∀ d : Table,(∃ p∈ts,high (askAt d p)=true) ↔ ∃ e∈l,lamp (label e) (save d)=true := by
  induction ts with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p ts ih =>
    obtain ⟨e,t⟩ := one (u p List.mem_cons_self)
    obtain ⟨l,v,w⟩ := ih (fun q m => u _ (List.mem_cons_of_mem _ m))
    refine ⟨e::l,by simp [v],?_⟩
    intro d
    rw [some_more,some_more,w,actual,t]

theorem paid_lower (ts : List Probe) (u : ∀ p∈ts,fee p=1)
    (h : Hits ts) : 5≤ts.length := by
  obtain ⟨l,t,k⟩ := lift_list ts u
  rw [← t]
  apply five
  apply exact_hit.mp
  intro x m
  have d := (k (fill x)).mp (h _ (by rwa [saved]))
  rwa [saved] at d

theorem physical : Hits [wire 1,wire 2,wire 3,wire 7,wire 11] := (hits basis).mpr spanning

end Xinghan.Marked.Listen.Hear.Faces
