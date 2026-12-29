import FifteenTradeSide

/-!
第 1 组的第二次提问亮了，若末位为二，用一次旧的同组回答抵消干扰。末题只改动一处，费用限制在两点。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def test (t : P) (z : Bool) := forkAt .a t z
def on (q : State) : Rule := fork q fun _ => stop

def lowThree (t : P) :=
  fork (test t true) fun z =>
  fork (test t false) fun _ =>
  on (test (other t) z)

theorem changed (hx : balanced t x) (hy : balanced t y) (l : P.a=x.total)
    (r : P.a=y.total) (e : see x (lowThree t)=see y (lowThree t)) : x=y := by
  rw [lowThree] at e
  obtain ⟨c,f⟩ := first e
  obtain ⟨b',g⟩ := first f
  rw [on] at g
  have v := (first g).1
  simp only [test,forkAt,notched l hx.1,notched r hy.1] at c b' v
  have z : notch t (spot x (notch t x.second))=notch t (spot y (notch t x.second)) := by
    cases a : notch t x.second with
    | true => exact c
    | false => exact b'
  change notch (other t) (spot x (notch t x.second))=notch (other t) (spot y (notch t x.second)) at v
  have k := congr (congrArg Bool.xor z) v
  rw [shared2 _ _ hx.2.1,shared2 _ _ hx.2.1] at k
  have t' := bits_suffice hx hy b' c k
  exact restore (l.symm.trans r) hx hy t'.1 t'.2

def inverted := fork (wide .a) fun z => lowThree (pick z)

theorem inverted_ok (hx : Shut x) (hy : Shut y) (l : P.a=x.total)
    (r : P.a=y.total) (e : see x inverted=see y inverted) : x=y := by
  rw [inverted] at e
  obtain ⟨c,t⟩ := first e
  have u := first_wide r hy
  rw [← c] at u
  exact changed (first_wide l hx) u l r t

end Xinghan.Marked.Listen.Hear.Trade
