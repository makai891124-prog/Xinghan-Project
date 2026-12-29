import FifteenWindowFalse

/-!
无论最后一轮选什么次序，卷 30 的第一次亮必与卷 1 或 31 中至少一张完全相同。甚至单人、一次变化也无法保证知道最后一刻持哪一卷。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def TwinAt (l : Route) (i j : Nat) := ∀ n,dark (l.take n) i=dark (l.take n) j

theorem disjoint (e : Border) :
    e.read (faceAt 29)=(e.read (faceAt 0) || e.read (faceAt 30)) := by
  obtain ⟨r,s,t⟩ := e
  cases r <;> cases s <;> cases t <;> rfl

theorem first (l : Route) : TwinAt l 29 0 ∨ TwinAt l 29 30 := by
  induction l with
  | nil => exact .inl (by simp [TwinAt,dark])
  | cons e l ih =>
    have q (n i : Nat) : dark ((e::l).take (n+1)) i=
        (!(e.read (faceAt i)) && dark (l.take n) i) := by simp [dark]
    have hit (i : Nat) (u : e.read (faceAt i)=true) (w : e.read (faceAt 29)=true) :
        TwinAt (e::l) 29 i := by
      intro n
      cases n with
      | zero => rfl
      | succ n => rw [q,q,u,w];rfl
    cases a : e.read (faceAt 0) with
    | true => exact .inl (hit _ a (by rw [disjoint,a];rfl))
    | false =>
      cases b : e.read (faceAt 30) with
      | true => exact .inr (hit _ b (by rw [disjoint,b];simp))
      | false =>
        have step {i} (v : TwinAt l 29 i) (m : e.read (faceAt i)=false) :
            TwinAt (e::l) 29 i := by
          intro n
          cases n with
          | zero => rfl
          | succ n => rw [q,q,disjoint,m,a,b,v n];rfl
        exact ih.imp (fun h => step h a) (fun h => step h b)

theorem always_two (l : Route) (u : d≠1) :
    ∃ j,(j=1 ∨ j=31) ∧ Agree d [l] (alone 30) (alone j) ∧
      Differs d (alone 30) (alone j) := by
  have step (j : Nat) (a : j=1 ∨ j=31) (k : TwinAt l 29 (j-1)) :
      Agree d [l] (alone 30) (alone j) := by
    have f := same_person (L:=[l]) (i:=30) (j:=j) (d:=d) (by decide) (by omega)
    apply f
    simp only [agrees,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true]
    exact fun n _ => decide_eq_true (k n)
  rcases first l with b|b
  · exact ⟨1,.inl rfl,step 1 (.inl rfl) b,separate_one (by decide) (by decide) u⟩
  exact ⟨31,.inr rfl,step 31 (.inr rfl) b,separate_one (by decide) (by decide) u⟩

end Xinghan.Marked.Listen.Hear.Census.Window
