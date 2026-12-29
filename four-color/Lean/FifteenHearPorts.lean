import FifteenHearRound

/-!
九种共同标定各有一张短点表。先标一条内边或不标，再选外线一或二，最后由余数补零号线。核对真实题目与指定标定一致。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}
variable {z : Bool}

/-- `e=0` means no inner mark. `h` specifies which side port, if any, gets one mark.
    The first port is filled last to match the prescribed charge. -/
def supply (r : P) (e : Nat) (h : P) : Probe :=
  let d := if e=0 then bare else tick e
  let w := if e=0 then P.z else P.a
  let k := if h=P.z then P.z else P.a
  ⟨d,(-r+ -(w+k),if h=.a then .a else .z,if h=.b then .a else .z)⟩

def issue (q : State) : Probe :=
  match q.core,q.first,q.second,q.third with
  | .z,.z,.z,.z => supply q.total 0 .z
  | .z,.z,.z,.a => supply q.total 11 .b
  | .z,.z,.z,.b => supply q.total 8 .z
  | .z,.a,.z,.z => supply q.total 5 .a
  | .z,.b,.z,.z => supply q.total 3 .b
  | .z,.z,.a,.z => supply q.total 4 .z
  | .z,.z,.b,.z => supply q.total 7 .a
  | .a,.a,.a,.a => supply q.total 0 .b
  | .a,.b,.a,.a => supply q.total 5 .z
  | _,_,_,_ => make q

theorem issued (q : State) : shape (issue q)=q := by
  rcases q with ⟨r,i,j,k,l⟩
  unfold issue
  dsimp only
  split
  all_goals first | exact done _ | cases r <;> rfl

def realLow := translate issue low

theorem issued_exact : Exact realLow := by
  intro d b e
  simp only [realLow,execute,moved,actual,issued] at e
  exact future (economized _ _ e)

theorem real_depth : depth realLow=12 := (same_depth issue low).trans low_depth

end Xinghan.Marked.Listen.Hear
