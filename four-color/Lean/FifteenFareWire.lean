import FifteenFareTripod

/-!
每个单点题只看十二条真边中的一条。四行读数有三条共享约束。非核心三位确定核心盲点。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def Tight (a : State) :=
  (a.core=P.z ↔ a.first=P.z) ∧
  (a.core=P.b ↔ a.second=P.b) ∧
  (a.core=P.a ↔ a.third=P.a)

theorem copied {d : Table} (g : ∀ e ∈ allWires, assign p e=d e) :
    shape p=shape (stick d) := by
  have f := (cap concrete).actual_face p.cap3 p.inside bare
  have a := (cap concrete).left_agrees p.cap3 p.inside bare
  have s : mirror p=mirror (stick d) := by
    apply same_save
    intro i m
    exact (a i m).symm.trans (g i (List.mem_append_right _ m))
  have z : p.cap3=(stick d).cap3 := by
    change _=Triple.face ports d
    rw [← f]
    change (assign p 0,assign p 1,assign p 2)=(d 0,d 1,d 2)
    rw [g 0 (by decide),g 1 (by decide),g 2 (by decide)]
  have u : phase p=phase (stick d) := by simp only [phase,z]
  have v : focus p=focus (stick d) := by
    change bucket p.cap3 + -(mirror p).total = bucket (stick d).cap3 + -(mirror (stick d)).total
    rw [z,s]
  simp only [shape,s,u,v]

theorem same_zero (h : fee p=0) : shape p=shape (stick bare) := by
  rw [fee_as_mass] at h
  exact copied (d:=bare) (zeros h)

theorem single_edge (h : fee p=1) : Tight (shape p) := by
  rw [fee_as_mass] at h
  obtain ⟨i,m,u⟩ := Listen.single (by decide) h
  rw [copied u]
  simp [allWires,inner] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Tight <;> decide

theorem agree (h : Tight a) (k : Tight b)
    (i : a.first=b.first) (j : a.second=b.second) (l : a.third=b.third) : a.core=b.core := by
  cases e : a.core with
  | z => exact (k.1.mpr (i ▸ h.1.mp e)).symm
  | a => exact (k.2.2.mpr (l ▸ h.2.2.mp e)).symm
  | b => exact (k.2.1.mpr (j ▸ h.2.1.mp e)).symm

theorem adjacent_core (h : Tight a) (k : Tight b) (g : Adj a b) : a.core=b.core := by
  rcases g with ⟨_,i,j,l⟩|f|f|f
  · exact agree h k i j l
  all_goals exact f.1

theorem no_loop (a : State) : ¬Adj a a := by simp [Adj]

end Xinghan.Marked.Listen.Hear.Fee
