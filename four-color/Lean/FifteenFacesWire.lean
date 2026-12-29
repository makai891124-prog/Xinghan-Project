import FifteenFacesBorder

/-!
固定位次。每道单点题恰好对应一条面间边。每条面间边都来自旧图上一条真边。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}

def rim : Nat → Border
  | 0 => ⟨.z,false,false⟩
  | 1 => ⟨.b,false,false⟩
  | 2 => ⟨.a,false,false⟩
  | 3 => ⟨.b,false,true⟩
  | 4 => ⟨.z,true,false⟩
  | 5 => ⟨.a,true,false⟩
  | 6 => ⟨.a,true,true⟩
  | 7 => ⟨.a,false,true⟩
  | 8 => ⟨.z,false,true⟩
  | 9 => ⟨.b,true,true⟩
  | 10 => ⟨.z,true,true⟩
  | _ => ⟨.b,true,false⟩

def loc : Border → Nat
  | ⟨.z,false,false⟩ => 0
  | ⟨.b,false,false⟩ => 1
  | ⟨.a,false,false⟩ => 2
  | ⟨.b,false,true⟩ => 3
  | ⟨.z,true,false⟩ => 4
  | ⟨.a,true,false⟩ => 5
  | ⟨.a,true,true⟩ => 6
  | ⟨.a,false,true⟩ => 7
  | ⟨.z,false,true⟩ => 8
  | ⟨.b,true,true⟩ => 9
  | ⟨.z,true,true⟩ => 10
  | ⟨.b,true,false⟩ => 11

theorem from_loc (e : Border) : rim (loc e)=e ∧ loc e ∈ allWires := by
  obtain ⟨i,u,v⟩ := e
  cases i <;> cases u <;> cases v <;> decide

theorem to_loc (h : n∈allWires) :
    loc (rim n)=n ∧ shape (wire n)=label (rim n) ∧ fee (wire n)=1 := by
  simp [allWires,inner] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem face_question (e : Border) :
    fee (wire (loc e))=1 ∧ shape (wire (loc e))=label e := by
  obtain ⟨i,j⟩ := from_loc e
  have m := to_loc j
  exact ⟨m.2.2,m.2.1.trans (congrArg _ i)⟩

theorem one (h : fee p=1) : ∃ e : Border,shape p=label e := by
  rw [fee_as_mass] at h
  obtain ⟨i,t,k⟩ := Listen.single (by decide) h
  exact ⟨rim i,(Fee.copied k).trans (to_loc t).2.1⟩

theorem draw_one (h : fee p=1) : ∃ e : Border,
    ∀ (F : Paint) (x : State),Shows F x → lamp (shape p) x=e.read F := by
  obtain ⟨e,t⟩ := one h
  exact ⟨e,fun _ _ h => t.symm ▸ edge_read e h⟩

theorem covered (h : Shows F x) (k : Shows F y) : Fee.Twins x y := by
  intro p w
  by_cases e : (shape p).total=.b
  · obtain ⟨u,t⟩ := draw_one ((Fee.two_cost e).resolve_right (by omega))
    exact (t F _ h).trans (t F _ k).symm
  simp [lamp,h.1,k.1,e]

end Xinghan.Marked.Listen.Hear.Faces
