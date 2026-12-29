import FifteenCensusSharp

/-!
前两问后留下不足二十人时，两个试验的四个三进制坐标中恰好一个不同。不同的那一项必在共同方向的两侧。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces Q Tree Mean
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {e : Border} {F G : Paint}
variable {t : Border} {x y : State}

def score (x y : State) := four .b (meet x y)

theorem if_cheap (w : score x y<20) :
    (x.core≠y.core ∧ x.first=y.first ∧ x.second=y.second ∧ x.third=y.third) ∨
    (x.core=y.core ∧ ((x.first≠y.first ∧ x.second=y.second ∧ x.third=y.third) ∨
      (x.first=y.first ∧ x.second≠y.second ∧ x.third=y.third) ∨
      (x.first=y.first ∧ x.second=y.second ∧ x.third≠y.third))) := by
  unfold score at w
  have h := overlap .b x y
  simp only [add_difference,four_prod,two_forms] at h
  split at h <;> split at h <;> split at h <;> split at h <;>
    first | omega | simp_all

theorem omittedAxis (e : Border) (i : P) : axis (label e) i=i ↔ i=e.arm := by
  obtain ⟨j,s,t⟩ := e
  rw [label,axes]
  simp only [color]
  have a (x y : P) (h : y≠x) : -(x+y)≠y := by
    revert h;cases x <;> cases y <;> decide
  split
  next h =>
    have k := (Faces.orbit j).1
    rw [← h] at k
    split <;> simp_all [Ne.symm]
  split
  next h =>
    have k := (Faces.orbit j).2.1
    rw [← h] at k
    split <;> simp_all [Ne.symm]
  simp [eq_comm]

theorem near (u : score (label e) (label t)<20) :
    e.arm=t.arm ∧ ∃ i,axis (label e) i≠axis (label t) i ∧
      ∀ j,j≠i → axis (label e) j=axis (label t) j := by
  rcases if_cheap u with ⟨a,b,c,d⟩|⟨a,h⟩
  · have g : ∀ i,axis (label e) i=axis (label t) i := by
      intro i; cases i <;> assumption
    have p := (omittedAxis e e.arm).mpr rfl
    rw [g] at p
    exact (a ((omittedAxis _ _).mp p)).elim
  refine ⟨a,?_⟩
  rcases h with ⟨f,g,k⟩|⟨f,g,k⟩|⟨f,g,k⟩
  · exact ⟨.z,f,by intro i r;cases i <;> first | assumption | contradiction⟩
  · exact ⟨.b,g,by intro i r;cases i <;> first | assumption | contradiction⟩
  exact ⟨.a,k,by intro i r;cases i <;> first | assumption | contradiction⟩

end Xinghan.Marked.Listen.Hear.Census
