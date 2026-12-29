import FifteenPriorThree

/-!
只求见亮时的费用递推。当前还在场的每一份先付一点，后续只向灭者收费。全体有限自适应程序的最优值等于五步连通路中的最低值。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

def walk : List Border → State → Int
  | [], _ => 0
  | e::l, x => 1 + if lamp (label e) x then 0 else walk l x

theorem observed (l : List Border) (d : Table) :
    ((execute d (halt l)).length : Int)=walk l (save d) := by
  induction l with
  | nil => simp [halt,Faces.along,stopAt,execute,logBits,walk]
  | cons e l ih =>
    change ((execute d (stopAt (wire (loc e)::Faces.along l))).length:Int)=_
    rw [stopAt,execute,logBits,List.length_cons,real_read,walk]
    cases lamp (label e) (save d) with
    | true => rfl
    | false =>
      change (((execute d (halt l)).length+1 : Nat) : Int)=1+walk l (save d)
      rw [Int.natCast_add,ih,Int.natCast_one,Int.add_comm]

def weighed (W : Weights) (g : Event) (l : List Border) :=
  all (fun x => (W x:Int)*(yes (g x)*walk l x))

def nextCost (W : Weights) : Event → List Border → Int
  | _,[] => 0
  | g,e::l => mass W g + nextCost W (branch g (label e) false) l

theorem charge (W : Weights) (g : Event) (l : List Border) :
    nextCost W g l=weighed W g l := by
  induction l generalizing g with
  | nil =>
    rw [nextCost,weighed]
    simp only [walk,Int.mul_zero]
    rfl
  | cons e l ih =>
    rw [nextCost,ih,mass,weighed,weighed,← all_add]
    apply congrArg all
    funext x
    rw [walk,branch]
    cases v : g x <;> cases u : lamp (label e) x <;>
      simp [yes,Int.mul_add]

theorem measure_cost (W : Weights) (l : List Border) :
    nextCost W (dimmed []) l=pay W (halt l) := by
  rw [charge,weighed,pay]
  apply congrArg all
  funext x
  rw [minutes,observed,saved]
  by_cases i : x.total=P.b <;> simp [i,dimmed,yes]

theorem min_route (W : Weights) :
    ∃ l : List Border,l.length=5 ∧ Connected l ∧
      (∀ k,Connected k → nextCost W (dimmed []) l≤nextCost W (dimmed []) k) ∧
      (∀ s,Single s → Wins s → nextCost W (dimmed []) l≤pay W s) := by
  obtain ⟨l,i,h,_,_,q⟩ := best_hunt W
  refine ⟨l,i,h,?_,?_⟩
  · intro k a
    rw [measure_cost,measure_cost]
    exact q _ (one_per_stop (all_one _)) (wins_halt a)
  rw [measure_cost]
  exact q

end Xinghan.Marked.Listen.Hear.Prior
