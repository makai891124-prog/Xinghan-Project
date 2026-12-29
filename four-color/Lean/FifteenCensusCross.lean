import FifteenCensusPair

/-!
若一份六面符号的三对相对面都异号，那么在最省的两问之后它必然已经亮过。两条边在同一方向且恰好只换一个端点。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces Q Tree Mean
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {e : Border} {F G : Paint}
variable {t : Border} {x y : State}

def Opp (F : Paint) := ∀ j,mixed F j=true

theorem flanks (e : Border) :
    axis (label e) (Faces.turn e.arm)=color e.arm (Faces.turn e.arm) e.first ∧
    axis (label e) (Faces.turn (Faces.turn e.arm))=color e.arm (Faces.turn (Faces.turn e.arm)) e.last := by
  have a := (Faces.orbit e.arm).2.2
  simp only [label,axes,ite_true,ite_eq_right a.symm,and_self]

theorem pick_color {p q : P} {s u : Bool} (v : p≠q)
    (h : color p q s=color p q u) : s=u := by
  have k : -(p+q)≠p := by revert v;cases p <;> cases q <;> decide
  cases s <;> cases u <;> simp [color,k,k.symm] at *

theorem on_opp (v : Opp F) (e : Border) :
    e.read F=(across F e.arm ^^ (e.first ^^ e.last)) := by
  unfold Border.read Border.left Border.right
  rw [Faces.choose F (Faces.turn e.arm) e.first,Faces.choose F (Faces.turn (Faces.turn e.arm)) e.last, v,v]
  simp only [Bool.and_true,across,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem pass (u : score (label e) (label t)<20) (v : Opp F) :
    e.read F≠t.read F := by
  obtain ⟨r,i,k,m⟩ := near u
  have p : e.first=t.first ∨ e.last=t.last := by
    have a := Faces.orbit e.arm
    by_cases y : Faces.turn e.arm=i
    · have g := m (Faces.turn (Faces.turn e.arm)) (by rw [← y];exact a.2.2.symm)
      rw [(flanks e).2,r,(flanks t).2] at g
      exact .inr (pick_color (Faces.orbit _).2.1 g)
    have g := m (Faces.turn e.arm) y
    rw [(flanks e).1,r,(flanks t).1] at g
    exact .inl (pick_color (Faces.orbit _).1 g)
  intro h
  rw [on_opp v,on_opp v,r] at h
  have g : e.first=t.first ∧ e.last=t.last := by
    revert h p
    cases across F t.arm <;> cases e.first <;> cases t.first <;>
      cases e.last <;> cases t.last <;> decide
  have z : e=t := by
    obtain ⟨i,f,k⟩ := e
    obtain ⟨j,s,d⟩ := t
    simp only [Border.mk.injEq]
    exact ⟨r,g⟩
  exact k (by rw [z])

end Xinghan.Marked.Listen.Hear.Census
