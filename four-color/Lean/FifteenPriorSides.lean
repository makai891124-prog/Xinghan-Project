import FifteenPriorTrace

/-!
对一份六面符号，早交卷要求同号的每一侧都能用相邻面相接。立方体只缺三对相对面的直连，因而只需检查相对且同号的两面有没有第三个同号面。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

def GoodSide (F : Paint) :=
  ∀ v w : Face, v≠w → v.1=w.1 → F v=F w →
    ∃ t : Face, t.1≠v.1 ∧ F t=F v

def CanSave (F : Paint) :=
  ∃ (l : List Border) (e : Border),
    l.length=4 ∧ Silent F l ∧ Connected (l++[e])

def quiet (F : Paint) := (allWires.map rim).filter fun e => !(e.read F)

theorem honest (e : Border) : e ∈ quiet F ↔ e.read F=false := by
  have i : e∈allWires.map rim := List.mem_map.mpr ⟨loc e,(from_loc e).2,(from_loc e).1⟩
  simp [quiet,i]

theorem no_switch (F : Paint) : Silent F (quiet F) := fun _ m => (honest _).mp m

theorem around (u : Silent G (quiet F)) (a : v.1≠w.1) (x : F v=F w) : G v=G w := by
  obtain ⟨i,t⟩ := Fee.left_over a
  rcases ordered (forward (forward t)) with ⟨c,b⟩|⟨c,b⟩
  · have v' : (Border.mk i v.2 w.2).left=v := Prod.ext c.symm rfl
    have w' : (Border.mk i v.2 w.2).right=w := Prod.ext b.symm rfl
    have k := u ⟨i,v.2,w.2⟩ ((honest _).mpr (by simp [Border.read,v',w',x]))
    rw [Border.read,v',w'] at k
    exact by_xor k
  have w' : (Border.mk i w.2 v.2).left=w := Prod.ext c.symm rfl
  have v' : (Border.mk i w.2 v.2).right=v := Prod.ext b.symm rfl
  have k := u ⟨i,w.2,v.2⟩ ((honest _).mpr (by simp [Border.read,v',w',x]))
  rw [Border.read,v',w'] at k
  exact (by_xor k).symm

theorem follow_side (h : GoodSide F) (u : Silent G (quiet F)) (x : F v=F w) :
    G v=G w := by
  by_cases a : v.1=w.1
  · by_cases t : v=w
    · rw [t]
    obtain ⟨z,i,k⟩ := h v w t a x
    exact (around u i k).symm.trans (around u (by rwa [← a]) (k.trans x))
  exact around u a x

theorem bright (h : ¬Constant F) : ∃ e : Border,e.read F=true := by
  obtain ⟨x,t⟩ := (detected _).mpr h
  obtain ⟨e,_,m⟩ := (exact_hit.mpr Faces.spanning) x t.1
  exact ⟨e,(edge_read e t).symm.trans m⟩

end Xinghan.Marked.Listen.Hear.Prior
