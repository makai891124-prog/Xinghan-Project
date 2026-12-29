import FifteenFareRotate

/-!
对三个不同的数字 i、t、u，把 t 换成 u 所改变的恰好是 i 的读数。成对改动或同时改变三处，可以让全部单点题完全看不见。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}


def Flip (i t u : P) := i≠t ∧ i≠u ∧ t≠u
def row (i j k t : P) : State := ⟨.b,i,j,k,t⟩

theorem rotate_flip (h : Flip i t u) : Flip i u t := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem other_two (t : P) : ∃ i j,Flip t i j := by
  cases t with
  | z => exact ⟨.a,.b,by unfold Flip; decide⟩
  | a => exact ⟨.z,.b,by unfold Flip; decide⟩
  | b => exact ⟨.z,.a,by unfold Flip; decide⟩

theorem left_over (h : i≠j) : ∃ k, Flip i j k := by
  obtain ⟨u,v,t⟩ := other_two i
  rcases three_values t.1 t.2.1 t.2.2 j with e|e|e
  · exact (h e).elim
  · exact ⟨v,e ▸ t⟩
  exact ⟨u,e ▸ rotate_flip t⟩

theorem toggle (h : Flip i t u) (r : P) : (side r t ^^ side r u) = side r i := by
  rcases h with ⟨l,m,n⟩
  rcases three_values l m n r with e|e|e <;>
    rw [← e] <;> simp [side,l,l.symm,m,m.symm,n,n.symm]

theorem same_test {s : P} (h : r=i ↔ s=i) : side r i=side s i := by
  unfold side
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; grind

theorem xor_row {w : State} (x y : State) :
   (measure w x ^^ measure w y)=
    ((side w.core x.core ^^ side w.core y.core) ^^
    ((side w.first x.first ^^ side w.first y.first) ^^
    ((side w.second x.second ^^ side w.second y.second) ^^
     (side w.third x.third ^^ side w.third y.third)))) := by
  simp only [measure,Bool.xor_assoc,Bool.xor_left_comm]

theorem by_xor {x y : Bool} (h : (x ^^ y)=false) : x=y := by
  revert h; cases x <;> cases y <;> decide

theorem turn1 {o f w v : P} (h : Flip d.i i j) (k : Flip d.i o f) :
    Hidden d.i d.j d.k (row i o w v) (row j f w v) := by
  intro q t
  apply by_xor
  rw [xor_row]
  simp only [row,toggle h,toggle k,same_test t.1,Bool.xor_self,Bool.xor_false]

theorem turn2 {o f w v : P} (h : Flip d.j i j) (k : Flip d.j o f) :
    Hidden d.i d.j d.k (row i w o v) (row j w f v) := by
  intro q t
  apply by_xor
  rw [xor_row]
  simp only [row,toggle h,toggle k,same_test t.2.1,Bool.xor_self,Bool.xor_false,Bool.false_xor]

theorem turn_all {o f w v l : P} (h : Flip d.i i j) (k : Flip d.j o f)
    (j' : Flip d.k w v) : Hidden d.i d.j d.k (row l i o w) (row l j f v) := by
  intro q t
  apply by_xor
  rw [xor_row]
  have a := same_test t.1
  have b := same_test t.2.1
  have c := same_test t.2.2
  simp only [row,toggle h,toggle k,toggle j',← a,← b,← c,Bool.xor_self,Bool.false_xor]
  rcases three_values d.ij d.ik d.jk q.core with e|e|e <;>
    rw [← e] <;> simp [side,d.ij,d.ij.symm,d.ik,d.ik.symm,d.jk,d.jk.symm]

end Xinghan.Marked.Listen.Hear.Fee
