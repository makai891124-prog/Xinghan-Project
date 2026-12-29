import FifteenRecallRegister

/-!
知道被撤命令的计数时，同余类可以相减。在已知两个旧段同效的前提下，能否交换两个新段也能单独判定。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

theorem remove (p : 0<n) (a b t : Nat) (h : (a+t)%n=(b+t)%n) : a%n=b%n := by
  have e := congrArg (fun z => (z+(n-t%n))%n) h
  rw [← Nat.add_mod_mod a t,← Nat.add_mod_mod b t,Nat.mod_add_mod,Nat.mod_add_mod,
    Nat.add_assoc,Nat.add_assoc b] at e
  have f : t%n+(n-t%n)=n := by have := Nat.mod_lt t p; omega
  rwa [f,Nat.add_mod_right,Nat.add_mod_right] at e

theorem cancel (p : 0<n) (t : History) : Same n (w++t) (v++t) ↔ Same n w v := by
  rw [exact p,exact p,clock_join,clock_join]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  simp only [plus,clock,Prod.mk.injEq] at e ⊢
  have a := remove p _ _ _ e.1
  simp only [Nat.mod_mod] at a
  exact ⟨a,by omega⟩

theorem swappable (p : 0<n) (t w : History) : Same n (t++w) (w++t) := by
  rw [exact p,clock_join,clock_join]
  simp [plus,Nat.add_comm]

theorem cancellation (p : 0<n) (t : History) : Same n (t++w) (t++v) ↔ Same n w v := by
  rw [exact p,(exact p).mp (swappable p t w),(exact p).mp (swappable p t v),
      ←exact p,cancel p]

theorem separate (p : 0<n) (h : Same n w v) :
    Same n (t++w) (u++v) ↔ Same n t u := by
  rw [exact p,joined ((exact p).mp h),←exact p,cancel p]

def removeCount (n i j : Nat) := (i+(2*n-j))%(2*n)

theorem minus (p : 0<n) (t w : History) :
    removeCount n (small n (t++w)) (small n t) = small n w := by
  have z : sl t%(2*n)+(2*n-sl t%(2*n))=2*n := by
    have := Nat.mod_lt (sl t) (by omega : 0<2*n)
    omega
  unfold removeCount small
  have f : sl (t++w)=sl w+sl t := by simp [sl,Nat.add_comm]
  rw [f,← Nat.add_mod_mod (sl w) (sl t),Nat.mod_add_mod,Nat.add_assoc,z,Nat.add_mod_right]

end Xinghan.Marked.Recall
