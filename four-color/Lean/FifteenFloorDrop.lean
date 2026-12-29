import FifteenFloorFinish

/-!
第 0 组费用达到六点的那个时刻，若另两组已经花掉的下界至多为七，就能把此前所有第 2 组题严格改写成单点题，接回末段证明。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {U V A : List Probe} {r : P} {k : Bool → Physical}

theorem within_three (t : inside .b V) (h : paid V≤3) :
    ∃ l : List Border,l.length=paid V ∧ shard .b V=remain l := by
  induction V with
  | nil => exact ⟨[],rfl,by funext x;simp [remain,shard,Fee.tests,unlit]⟩
  | cons p V ih =>
    have i := t p List.mem_cons_self
    have w : paid (p::V)=fee p+paid V := rfl
    have f := (two_cost i).resolve_right (by omega)
    obtain ⟨l,y,b⟩ := ih (fun q m => t q (List.mem_cons_of_mem _ m)) (by omega)
    obtain ⟨a,v⟩ := Faces.one f
    exact ⟨a::l,by rw [List.length_cons,w];omega,by rw [cons_left i,b,add_single v]⟩

theorem drop_zero (a : exact g s)
    (i : Holds (shard .a U) g) (j : Holds (shard .b V) g)
    (t : inside .b V) (r : 2*U.length+paid V≤7)
    (w : 2*U.length+paid V+worst fee s≤16) : False := by
  have b : paid V≤3 := by
    by_cases u : U.length<2
    · have := one_tall (use_sub i a) u
      omega
    omega
  obtain ⟨l,f,y⟩ := within_three t b
  rw [y] at j
  by_cases d : U.length≤2
  · exact forget_zero a i j d (by omega) (by omega)
  have := one_left (by omega : l.length≤1) (use_sub j a)
  omega

end Xinghan.Marked.Listen.Hear.Floor
