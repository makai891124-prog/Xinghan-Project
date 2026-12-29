import FifteenTradeMiddle

/-!
只让早先的读数决定时间次序。三组都可能暂时沉默，因此在第六至第九问中穿插改变组别。
-/
namespace Xinghan.Marked.Listen.Hear.Trade

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P}
variable {s f g : Rule} {z : Bool}

def nine := fork (bar .a .a) fun z => if z then cheapFour .a else shortSide
def eight := fork sideTest fun z => if z then longSide else nine
def seven := fork (bar .a .b) fun z => if z then interrupt else eight
def six := fork (bar .z .a) fun z => if z then cheapFour .z else seven

def five :=
  fork (bar .a .z) fun z =>
    if z then fork (bar .a .b) (fun _ => series (fit .a)) else six

def strategy := round .z (round .b five)

theorem last_eight (h : later x) (k : later y)
    (e : see x eight=see y eight) : x=y := by
  rw [eight] at e
  obtain ⟨t,f⟩ := first e
  cases a : lamp sideTest x <;> rw [a] at f
  · simp only [Bool.false_eq_true,ite_false,nine] at f
    obtain ⟨q,g⟩ := first f
    cases b' : lamp (bar .a .a) x <;> rw [b'] at g
    · exact short_side (final_side h b') (final_side k (q.symm.trans b')) a (t.symm.trans a) g
    have u := bright b'
    have v := bright (q.symm.trans b')
    exact cheap_reads u v (middle_late h u) (middle_late k v) g
  have u : P.b=x.total := signal a
  have v : P.b=y.total := signal (t.symm.trans a)
  exact long_side ⟨u,pivot u h.1.2.1⟩ ⟨v,pivot v k.1.2.1⟩ t f

theorem last_six (h : screened x) (k : screened y)
    (e : see x six=see y six) : x=y := by
  rw [six] at e
  obtain ⟨t,f⟩ := first e
  cases a : lamp (bar .z .a) x <;> rw [a] at f
  · simp only [Bool.false_eq_true,ite_false,seven] at f
    obtain ⟨q,g⟩ := first f
    cases b' : lamp (bar .a .b) x <;> rw [b'] at g
    · exact last_eight ⟨h,a,b'⟩ ⟨k,t.symm.trans a,q.symm.trans b'⟩ g
    have c := q.symm.trans b'
    exact interrupted ⟨⟨bright b',h.2.2⟩,b'⟩ ⟨⟨bright c,k.2.2⟩,c⟩ g
  have u := bright a
  have v := bright (t.symm.trans a)
  exact cheap_reads u v (pivot u h.1) (pivot v k.1) f

theorem works : Good strategy := by
  intro x y e
  rw [strategy] at e
  rcases round_reads e with t|⟨t,i,a⟩
  · exact t
  rcases round_reads a with u|⟨u,j,f⟩
  · exact u
  rw [five] at f
  obtain ⟨g,q⟩ := first f
  cases b' : lamp (bar .a .z) x <;> rw [b'] at q
  · exact last_six ⟨t,u,b'⟩ ⟨i,j,g.symm.trans b'⟩ q
  simp only [ite_true] at q
  obtain ⟨v,c⟩ := first q
  exact cheap_eight (bright b') (bright (g.symm.trans b')) g v c

end Xinghan.Marked.Listen.Hear.Trade
