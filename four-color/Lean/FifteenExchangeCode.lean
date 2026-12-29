import FifteenExchangeResidual

/-!
同一组四条边，读数顺序为 CD、AC、AD、BC、BD、AB。
-/
namespace Xinghan.Marked.Exchange.Sixteen

open Q Pivot Wide

def smallL := light [4] panel [[1,2,0],[3,4],[1,4],[0,4]]
def smallR := light [4] panel [[3,4],[2,4],[1,4],[0,4]]

theorem first {a b : Nat} (ia : a ∈ panel) (ib : b ∈ panel) (e : a ≠ b) :
    movieL a b = smallL a b := by
  have u := checkRows_iff.mp (show checkRows (zero++panel) left = true from by decide)
  exact remaining (k := [6,5]) (t := [4]) (by decide) u.1 u.2 rfl (by decide) ia ib e

theorem second {a b : Nat} (ia : a ∈ panel) (ib : b ∈ panel) (e : a ≠ b) :
    movieR a b = smallR a b := by
  have u := checkRows_iff.mp (show checkRows (zero++panel) right = true from by decide)
  exact remaining (k := [6,5]) (t := [4]) (by decide) u.1 u.2 rfl (by decide) ia ib e

def code (w : Nat → Nat → Bool) :=
  [w 2 3,w 0 2,w 0 3,w 1 2,w 1 3,w 0 1]

theorem observations :
    code movieL = [true,true,true,true,true,false] ∧
    code movieR = [true,true,true,true,true,true] := by
  rw [code,code]
  rw [first (a := 2) (b := 3) (by decide) (by decide) (by decide),
      first (a := 0) (b := 2) (by decide) (by decide) (by decide),
      first (a := 0) (b := 3) (by decide) (by decide) (by decide),
      first (a := 1) (b := 2) (by decide) (by decide) (by decide),
      first (a := 1) (b := 3) (by decide) (by decide) (by decide),
      first (a := 0) (b := 1) (by decide) (by decide) (by decide)]
  rw [second (a := 2) (b := 3) (by decide) (by decide) (by decide),
      second (a := 0) (b := 2) (by decide) (by decide) (by decide),
      second (a := 0) (b := 3) (by decide) (by decide) (by decide),
      second (a := 1) (b := 2) (by decide) (by decide) (by decide),
      second (a := 1) (b := 3) (by decide) (by decide) (by decide),
      second (a := 0) (b := 1) (by decide) (by decide) (by decide)]
  decide

end Xinghan.Marked.Exchange.Sixteen
