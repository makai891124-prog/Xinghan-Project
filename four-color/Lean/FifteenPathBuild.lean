import FifteenPathExact

/-!
组的大小可以不同，组在长词里也可以交错。这里显式按原字位从右到左排列各组，消除上界对存在有序位置表的前提。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n}

/-- By prepending a physical letter to the word, append it at the end
    of its own block. This orders each block by decreasing original index. -/
structure Row (s : Blocks n) where
  pos : Nat → Nat → Nat
  ref : ∀ j, pos j 0=0
  real : ∀ j k, 0<k → k≤size s j → ∃ p : Fin n, pos j k=p.val+1 ∧ s p=j
  cover : ∀ p : Fin n, ∃ k, 0<k ∧ k≤size s (s p) ∧ pos (s p) k=p.val+1
  todo : List Index
  count : todo.length=n
  elements : ∀ x, x∈todo ↔ Legal s x

def Row.order (a : Row s) : Order s where
  pos := a.pos
  ref := a.ref
  localize := by
    intro j k b w
    by_cases h : 0<k
    · obtain ⟨p,g,t⟩ := a.real j k h b
      rw [g,wire_letter,wire_letter]
      simp [keep,t]
    rw [show k=0 by omega,a.ref,wire_zero,wire_zero]
  identify := by
    intro w v r
    funext p
    obtain ⟨k,_,a₀,g⟩ := a.cover p
    have h := r (s p) k a₀
    rwa [g,wire_letter,wire_letter] at h
  todo := a.todo
  count := a.count
  elements := a.elements

def Row.nil (s : Blocks 0) : Row s where
  pos := fun _ _ => 0
  ref := fun _ => rfl
  real := by intro j k h a; simp [size] at a;omega
  cover := fun p => Fin.elim0 p
  todo := []
  count := rfl
  elements := by intro x; simp [Legal,size]

def Row.cons (s : Blocks (n+1)) (a : Row (tail s)) : Row s where
  pos := fun j k => if k=0 then 0 else if k≤size (tail s) j then a.pos j k+1 else 1
  ref := fun j => by simp
  real := by
    intro j k h t
    rw [ite_eq_right (by omega)]
    split
    · rename_i z
      obtain ⟨p,y,v⟩ := a.real j k h z
      exact ⟨p.succ,by simp [y],v⟩
    refine ⟨0,rfl,?_⟩
    rw [size] at t
    split at t <;> first | assumption | omega
  cover := by
    intro p
    refine Fin.cases ?_ (fun q => ?_) p
    · exact ⟨size (tail s) (s 0)+1,by omega,by simp [size],by simp;omega⟩
    obtain ⟨k,h,r,u⟩ := a.cover q
    have y : s q.succ=tail s q := rfl
    exact ⟨k,h,by rw [size,y];omega,by simp [y,Nat.ne_of_gt h,r,u]⟩
  todo := (s 0,size (tail s) (s 0))::a.todo
  count := by simp [a.count]
  elements := by
    rintro ⟨i,p⟩
    simp only [List.mem_cons,a.elements,Legal,size,Prod.mk.injEq]
    by_cases e : s 0=i
    · subst i;simp;omega
    simp [e,Ne.symm e]

def rows : {n : Nat} → (s : Blocks n) → Row s
  | 0,s => Row.nil s
  | _+1,s => Row.cons s (rows (tail s))

def standard (s : Blocks n) := (rows s).order

theorem any_split (s : Blocks n) (d : Nat) :
    Survey s (n+d) (fun _ => 0) ↔ deals s d :=
  survey_exact (standard s) d

end Xinghan.Marked.Contact.Span.Echo.Local
