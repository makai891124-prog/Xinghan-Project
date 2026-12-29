import FifteenFloorRoute

/-!
删去不可能到达的分支后，费用下界落在某一张真实旧表上。给出所有最坏问数与最坏点数预算的精确充要条件。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

theorem true_worst (a : Exact s) : ∃ v : Table,23≤outlay s v := by
  apply Classical.byContradiction
  intro k
  have h (v : Table) : outlay s v≤22 := by
    have q : ¬23≤outlay s v := fun f => k ⟨v,f⟩
    omega
  obtain ⟨t,e,_,w⟩ := from_inputs a (fun v => (true_limit s v).1) h
  have := at_least e
  omega

def Meets (s : Physical) (n m : Nat) := Exact s ∧ ∀ v : Table,
  (execute v s).length≤n ∧ outlay s v≤m

theorem trade_ok : Meets Trade.offer 13 23 := ⟨Trade.sound,Trade.actual_bounds⟩

theorem low_ok : Meets realLow 12 24 := ⟨optimum_real.1,optimum_real.2.1⟩

theorem area (a : Meets s n m) :
    12≤n ∧ 23≤m ∧ (13≤n ∨ 24≤m) := by
  obtain ⟨v,k⟩ := length_witness a.1
  obtain ⟨y,u⟩ := true_worst a.1
  have b := (a.2 v).1
  have d := (a.2 y).2
  refine ⟨by omega,by omega,?_⟩
  by_cases w : 13≤n
  · exact .inl w
  obtain ⟨x,g⟩ := dot_witness a.1 (fun x => Nat.le_trans (a.2 x).1 (by omega))
  exact .inr (Nat.le_trans g (a.2 x).2)

theorem relax {u v : Nat} (f : Meets s n m) (x : n≤u) (y : m≤v) : Meets s u v :=
  ⟨f.1,fun t => ⟨Nat.le_trans (f.2 t).1 x,Nat.le_trans (f.2 t).2 y⟩⟩

theorem frontier (n m : Nat) :
    (∃ s : Physical, Meets s n m) ↔ (12≤n ∧ 24≤m) ∨ (13≤n ∧ 23≤m) := by
  constructor
  · rintro ⟨s,h⟩
    have := area h
    omega
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨_,relax low_ok a b⟩
  exact ⟨_,relax trade_ok a b⟩

theorem some_input (s : Physical) (a : Exact s) :
    ∃ v : Table,13≤(execute v s).length ∨ 24≤outlay s v := by
  apply Classical.byContradiction
  intro t
  have f : Meets s 12 23 := by
    refine ⟨a,fun v => ?_⟩
    have k : ¬(13≤(execute v s).length ∨ 24≤outlay s v) := fun e => t ⟨v,e⟩
    omega
  have := area f
  omega

end Xinghan.Marked.Listen.Hear.Floor
