import FifteenFarePrune

/-!
最坏路径必须有真实的旧表。先最小化最坏提问数，再在此限制下最小化最坏新增点数。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}

def outlay (s : Physical) (v : Table) : Nat :=
  match s with
  | stop => 0
  | fork p k => fee p + outlay (k (high (askAt v p))) v

theorem true_bill (s : Physical) (v : Table) : outlay s v=spent s (save v) := by
  induction s with
  | stop => rfl
  | fork p k ih => rw [outlay,spent,actual,ih]

theorem true_limit (s : Physical) (v : Table) :
    (execute v s).length ≤ depth s ∧ outlay s v ≤ worst fee s := by
  rw [true_bill,shape_real]
  exact bounds _ _

theorem from_inputs (h : Exact s) (d : ∀ v, (execute v s).length≤n)
    (f : ∀ v, outlay s v≤m) : ∃ t : Physical, Exact t ∧ depth t≤n ∧ worst fee t≤m := by
  have a : safe (fun _ => true) s n m := by
    intro x _
    have b := d (fill x)
    have c := f (fill x)
    rw [shape_real,saved] at b
    rw [true_bill,saved] at c
    exact ⟨b,c⟩
  obtain ⟨t,i,j,k⟩ := prune a
  refine ⟨t,?_,i,j⟩
  intro v w q
  apply h
  rw [shape_real,shape_real] at q ⊢
  change play t (save v)=play t (save w) at q
  rw [k _ rfl,k _ rfl] at q
  exact q

theorem length_witness (h : Exact s) : ∃ v,12≤(execute v s).length := by
  apply Classical.byContradiction
  intro d
  have f (v : Table) : (execute v s).length≤11 := by
    have a : ¬12≤(execute v s).length := fun t => d ⟨v,t⟩
    omega
  obtain ⟨t,e,b,_⟩ := from_inputs h f (fun v => (true_limit s v).2)
  have i := lower e
  omega

theorem dot_witness (h : Exact s) (d : ∀ v, (execute v s).length≤12) :
    ∃ v,24≤outlay s v := by
  apply Classical.byContradiction
  intro i
  have f (v : Table) : outlay s v≤23 := by
    have a : ¬24≤outlay s v := fun t => i ⟨v,t⟩
    omega
  obtain ⟨t,e,b,c⟩ := from_inputs h d f
  have v := lower_dots e b
  omega

theorem optimum_real : Exact realLow ∧
    (∀ v,(execute v realLow).length≤12 ∧ outlay realLow v≤24) ∧
    (∀ s : Physical,Exact s →
      (∃ v,12≤(execute v s).length) ∧
      ((∀ v,(execute v s).length≤12) → ∃ v,24≤outlay s v)) := by
  refine ⟨issued_exact,?_,fun s h => ⟨length_witness h,dot_witness h⟩⟩
  intro v
  have e := true_limit realLow v
  rw [real_depth,real_cost] at e
  exact e

end Xinghan.Marked.Listen.Hear.Fee
