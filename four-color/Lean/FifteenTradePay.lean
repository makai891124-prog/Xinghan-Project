import FifteenTradePath

/-!
多一道题可将最坏费用从二十四降到二十三。若要求所有真实旧表都最多付二十三点，十三问已经是最少的。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def place (q : State) :=
  if q=wide .a then supply .a 8 .b
  else if q=cross then supply .a 6 .a
  else if q=twins .b .a then wire 7
  else if q=twins .b .b then wire 6
  else issue q

theorem placed (q : State) : shape (place q)=q := by
  unfold place
  split
  next h => subst q; rfl
  split
  next h => subst q; rfl
  split
  next h => subst q; rfl
  split
  next h => subst q; rfl
  exact issued q

def offer := translate place strategy

theorem sound : Exact offer := by
  intro d v e
  simp only [offer,execute,moved,actual,placed] at e
  exact future (works _ _ e)

def pay (q : State) := fee (place q)

theorem replace_cost (s : Rule) :
    worst fee (translate place s)=worst pay s := by
  induction s with
  | stop => rfl
  | fork q f ih =>
    rw [translate,worst,worst,ih,ih]
    rfl

theorem first_pair (r : P) (s : Rule) :
    worst pay (round r s)=pay (bar r .z)+pay (bar r .b)+
      max (worst pay s) (worst pay (series (fit r))) := by
  simp only [round,worst,Bool.false_or,Bool.true_or,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem tall : depth offer=13 := by
  rw [offer,same_depth,strategy,round_depth,round_depth]
  rfl

theorem leaves :
    worst pay (cheapFour .z)=12 ∧ worst pay (cheapFour .a)=8 ∧
    worst pay shortSide=6 ∧ worst pay longSide=10 ∧ worst pay interrupt=10 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem expense : worst fee offer=23 := by
  rw [offer,replace_cost,strategy,first_pair,first_pair]
  obtain ⟨i,j,k,l,t⟩ := leaves
  simp only [five,six,seven,eight,nine,worst,Bool.false_eq_true,ite_false,ite_true,i,j,k,l,t]
  rfl

theorem exchange : Exact offer ∧ depth offer=13 ∧ worst fee offer=23 ∧
    (∀ s : Physical,Exact s → (∀ v,Fee.outlay s v≤23) →
      ∃ v,13≤(execute v s).length) := by
  refine ⟨sound,tall,expense,?_⟩
  intro s h k
  apply Classical.byContradiction
  intro a
  have d (v : Table) : (execute v s).length≤12 := by
    have t : ¬13≤(execute v s).length := fun f => a ⟨v,f⟩
    omega
  obtain ⟨v,t⟩ := Fee.dot_witness h d
  have f := k v
  omega

theorem actual_bounds (v : Table) :
    (execute v offer).length ≤ 13 ∧ Fee.outlay offer v ≤ 23 := by
  have h := Fee.true_limit offer v
  rwa [tall,expense] at h

end Xinghan.Marked.Listen.Hear.Trade
