import FifteenFareNear

/-!
三道题把同组剩余压到两种以内，任意两道题都只能在恰好一处不同。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def three (a b c x : State) := yes (!measure a x && (!measure b x && !measure c x))

theorem three_count (r : P) (a b c : State) :
    8*four r (three a b c)=84+(cov r a b+cov r a c+cov r b c)+joint r a b c := by
  have e : (fun x => (8:Int)*three a b c x) =
      (fun x => (((units x + sign (measure a x)) + (sign (measure b x) + sign (measure c x)))+
        (value a b x+value a c x+value b c x))+triple a b c x) := by
    funext x
    simp only [units,triple,value,three]
    cases measure a x <;> cases measure b x <;> cases measure c x <;> rfl
  rw [← four_scale,e]
  simp only [four_add,number,single_sum,cov,joint]
  rfl

theorem triangle (h : four r (three a b c) ≤ 2) : Adj a b ∧ Adj a c ∧ Adj b c := by
  have f := three_count r a b c
  have t := tri_min r a b c
  have d := pair_bound r a b
  have e := pair_bound r a c
  have u := pair_bound r b c
  have g : -3≤joint r a b c := by
    rcases d with d|d
    · exact tri_near _ d.2 _
    rcases e with e|e
    · have w : joint r a b c=joint r a c b := by
        apply congrArg (four r)
        funext x
        rw [triple,triple,value,value,Int.mul_assoc,Int.mul_assoc,
          Int.mul_comm (sign (measure b x))]
      rw [w]
      exact tri_near _ e.2 _
    omega
  have i := pair_min r a b
  have j := pair_min r a c
  have k := pair_min r b c
  exact ⟨d.resolve_right (by omega) |>.2,e.resolve_right (by omega) |>.2,
    u.resolve_right (by omega) |>.2⟩

theorem three_near (h : count r [p,q,v] ≤ 2) :
    Adj (shape p) (shape q) ∧ Adj (shape p) (shape v) ∧ Adj (shape q) (shape v) := by
  apply triangle (r:=r)
  unfold three
  simpa [count,tests,left,unlit] using h

end Xinghan.Marked.Listen.Hear.Fee
