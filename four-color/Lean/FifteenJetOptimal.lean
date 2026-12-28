import FifteenJetCount

/-!
五点问题在全部三种封口上的最坏最少问数。四点问题限于两种亮的左端。预排达到适应式下界。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm

def allAnswers (x : EndFilm × Word n) : Marks n → Reply := answer x.1 x.2

def bits4 (n : Nat) : List (Marks n) := leftProbe n::(List.finRange n).map bitProbe

def bits5 (n : Nat) : List (Marks n) := (List.finRange n).map fused

theorem four_enough (n : Nat) : wins (bright (n:=n)) 4 (n+1) := by
  have size : (bits4 n).length=n+1 := by simp [bits4]
  unfold wins
  rw [← size]
  apply prearranged
  · intro q h
    simp only [bits4,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨i,_,rfl⟩ <;> exact Nat.le_refl _
  intro x y _ _ e
  have a : decode4 (bright x)=decode4 (bright y) := by
    apply Prod.ext
    · exact congrArg (fun r => r.2.1) (e (leftProbe n) (by simp [bits4]))
    funext i
    exact congrArg (fun r => !r.2.1)
      (e (bitProbe i) (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))))
  rw [four_reads,four_reads] at a;exact a

theorem five_enough (i : Fin n) : wins (allAnswers (n:=n)) 5 n := by
  have size : (bits5 n).length=n := by simp [bits5]
  suffices tree : Solves (allAnswers (n:=n)) 5 (bits5 n).length (fun _ => True) from
    by rw [size] at tree;exact tree
  apply prearranged
  · intro q h
    rcases List.mem_map.mp h with ⟨j,_,rfl⟩
    exact Nat.le_refl _
  rintro ⟨k,w⟩ ⟨j,v⟩ _ _ e
  have hit (h : Fin n) : answer k w (fused h)=answer j v (fused h) :=
    e _ (List.mem_map_of_mem (List.mem_finRange h))
  have a : decode5 i (answer k w)=decode5 i (answer j v) := by
    apply Prod.ext
    · exact congrArg fromTag (hit i)
    funext h
    exact congrArg fromBit (hit h)
  rw [five_reads,five_reads] at a;exact a

def uncons (x : Word (n+1)) : State n := (x 0,fun i => x i.succ)

theorem uncons_inj (x y : Word (n+1)) (e : uncons x=uncons y) : x=y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg Prod.fst e
  exact congrFun (congrArg Prod.snd e) j

theorem four_min {t} (h : wins (bright (n:=n)) 4 t) : n+1≤t :=
  necessary uncons uncons_inj (fun r => r.2.1) (fun _ e _ _ => one_four e) h

theorem five_min {t} (h : wins (allAnswers (n:=n)) 5 t) : n≤t :=
  necessary (fun w : Word n => (D,w)) (fun _ _ e => congrArg Prod.snd e) (fun r => r.2.2)
    (fun _ _ _ _ => one_five) h


theorem separates {X : Type} {cap t : Nat} {r : X → Marks n → Reply}
    {C : X → Prop} (tree : Solves r cap t C) {x y} (u : C x) (v : C y)
    (e : ∀ q : Marks n, q.length≤cap → r x q=r y q) : x=y := by
  induction tree with
  | endHere h => exact h _ _ u v
  | ask q h _ ih => exact ih (r y q) ⟨u,e q h⟩ ⟨v,rfl⟩

theorem impossible3 (n t : Nat) : ¬wins (bright (n:=n)) 3 t := by
  intro tree
  let z : Word n := fun _ => false
  have bad := separates tree (x:=(false,z)) (y:=(true,z)) trivial trivial
      (fun _ h => no_three _ _ h)
  exact Bool.false_ne_true (congrArg Prod.fst bad)

theorem impossible4 (i : Fin n) (t : Nat) : ¬wins (allAnswers (n:=n)) 4 t := by
  intro tree
  have bad := separates tree (x:=(D,fun _ => false)) (y:=(D,fun _ => true)) trivial trivial
      (fun _ h => no_four _ _ h)
  exact Bool.false_ne_true (congrFun (congrArg Prod.snd bad) i)

theorem impossible_all3 (n t : Nat) : ¬wins (allAnswers (n:=n)) 3 t := by
  intro tree
  let z : Word n := fun _ => false
  have bad := separates tree (x:=(C,z)) (y:=(S,z)) trivial trivial
      (fun _ h => no_three (false,z) (true,z) h)
  have bad' : C=S := congrArg Prod.fst bad
  contradiction

theorem end_only : wins (allAnswers (n:=0)) 4 1 := by
  apply Solves.ask (leftProbe 0) (Nat.le_refl _)
  intro r
  apply Solves.endHere
  rintro ⟨k,w⟩ ⟨j,v⟩ ⟨_,a⟩ ⟨_,b⟩
  have p : answer k w (leftProbe 0)=answer j v (leftProbe 0) := a.trans b.symm
  have q : k=j := by
    rw [read_left,read_left] at p
    cases k <;> cases j <;> first | rfl | cases p
  apply Prod.ext q
  funext i
  exact Fin.elim0 i

theorem not_empty (n cap : Nat) : ¬wins (allAnswers (n:=n)) cap 0 := by
  intro tree
  cases tree with
  | endHere h =>
    have e : C=S := congrArg Prod.fst (h (C,fun _ => true) (S,fun _ => true) trivial trivial)
    contradiction

end Xinghan.Marked.Contact.Span.Reach.Tangent
