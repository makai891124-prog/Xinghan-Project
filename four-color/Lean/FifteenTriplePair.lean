import FifteenTripleTable

/-!
一对首选相消时只须在一侧换成同价异相备选。两个备选也救不了的情形，按公式在三线处补点恰好达到严格下界。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}

open Mode Branch

variable {w : Row E → Q} {x y : Card E}

variable {x' y' : Card E}

/-- Only inspects saved cards. Does not recompute their internal waves. -/
def install (v : Star E) (s t : List E) (x y : Card E) :=
  joinDots v s t x.tag y.tag
    (tip (charge s x.tag + charge t y.tag) (phase v x + phase v y))

def selectPair (v : Star E) (s t : List E) (x x' y y' : Card E) :=
  if phase v x+phase v y≠.z then install v s t x y
  else if phase v x'≠phase v x then install v s t x' y
  else install v s t x y'

theorem install_best (p : Join s t f g v) {a b : Nat}
    (l : Least s f v a) (r : Least t g v b) (u : Ticket s f v a x) (w : Ticket t g v b y)
    (z : (a+b)%3=0 → phase v x+phase v y=.z → Locked s t f g v a b) :
    Cheapest (f++g) (install v s t x y) := by
  have e : install v s t x y = repair v s t f g x.tag y.tag := by
    simp only [repair,install,← u.correct,← w.correct,phase]
  rw [e]
  exact no_overpay p l r u.of_phase w.of_phase u.price w.price z

theorem cancels {i j k : P} (h : i+k=.z) (u : j+k=.z) : i=j := by
  have m := congrArg (fun t => t + -k) (h.trans u.symm)
  simpa only [assocp,pn,zp] using m

theorem two_enough (p : Join s t f g v) (l : Complete s f v x x') (r : Complete t g v y y') :
    Cheapest (f++g) (selectPair v s t x x' y y') := by
  unfold selectPair
  by_cases c : phase v x + phase v y=.z
  · rw [ite_eq_right (fun hn => hn c)]
    split
    next z =>
      exact install_best p l.least r.least l.two r.one (fun _ q => (z (cancels q c)).elim)
    next z =>
      apply install_best p l.least r.least l.one r.two
      intro n q
      have m := cancels ((addp _ _).trans q) ((addp _ _).trans c)
      refine ⟨n,?_⟩
      intro i j u w
      rw [l.all (Classical.byContradiction z) i u,r.all m j w,c]
  rw [ite_eq_left c]
  exact install_best p l.least r.least l.one r.one (fun _ q => (c q).elim)

end Xinghan.Marked.Triple
