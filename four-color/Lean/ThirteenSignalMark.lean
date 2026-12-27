import ThirteenSignalBoth

/-! 从同一位置的左右两份观测读出有向边。 -/

namespace Xinghan.Joint.Fifteen

def Log.alpha (a : Log) :=
  (a.l.g ∧ a.r.g ∧ ¬a.r.r ∧ a.r.p ∧ a.r.q) ∨
  (¬a.l.g ∧ a.l.p ∧ ¬a.r.g ∧ a.r.p) ∨
  (¬a.l.r ∧ a.l.q ∧ a.l.s ∧ ¬a.r.g ∧ a.r.p) ∨
  (¬a.l.p ∧ ¬a.l.s ∧ ¬a.r.r ∧ a.r.q ∧ a.r.s) ∨
  (¬a.l.p ∧ a.r.g ∧ ¬a.r.p ∧ a.t)

def Log.barAlpha (a : Log) :=
  (¬a.l.g ∧ ¬a.l.p ∧ ¬a.l.s ∧ ¬a.r.g) ∨
  (¬a.l.r ∧ a.l.s ∧ ¬a.r.g ∧ a.r.p) ∨
  (a.l.g ∧ ¬a.l.r ∧ ¬a.l.p ∧ ¬a.l.q ∧ a.r.r) ∨
  (a.l.g ∧ ¬a.l.r ∧ a.l.p ∧ ¬a.r.g ∧ a.r.s) ∨
  (a.l.g ∧ ¬a.l.r ∧ ¬a.l.q ∧ ¬a.r.g ∧ a.r.q ∧ ¬a.t) ∨
  (¬a.l.g ∧ a.l.p ∧ a.r.g ∧ a.t) ∨
  (¬a.l.g ∧ ¬a.l.p ∧ ¬a.l.q ∧ ¬a.l.s ∧ ¬a.r.r ∧ a.r.q)

def Log.beta (a : Log) :=
  (a.l.g ∧ a.l.p ∧ a.r.g ∧ ¬a.r.r ∧ a.r.p ∧ a.r.q) ∨
  (a.l.g ∧ ¬a.l.p ∧ a.l.q ∧ ¬a.r.p) ∨
  (¬a.l.g ∧ ¬a.l.q ∧ ¬a.l.s ∧ a.r.p ∧ a.r.q ∧ ¬a.r.s) ∨
  (a.l.r ∧ ¬a.l.p ∧ ¬a.r.p) ∨
  (¬a.l.q ∧ a.l.s ∧ ¬a.r.g ∧ a.r.p) ∨
  (a.l.g ∧ ¬a.l.p ∧ ¬a.r.p ∧ ¬a.r.q) ∨
  (¬a.l.p ∧ a.r.g ∧ ¬a.r.p ∧ a.t)

def Log.barBeta (a : Log) :=
  (¬a.l.g ∧ ¬a.l.q ∧ a.r.r ∧ a.r.p) ∨
  (¬a.l.g ∧ a.l.s ∧ ¬a.r.g) ∨
  (¬a.l.g ∧ a.l.p ∧ a.r.g ∧ ¬a.r.r ∧ a.r.q ∧ ¬a.r.s) ∨
  (¬a.l.r ∧ a.l.q ∧ a.l.s ∧ ¬a.r.g) ∨
  (¬a.l.g ∧ a.l.p ∧ a.r.r ∧ ¬a.r.p) ∨
  (¬a.l.p ∧ a.r.g ∧ ¬a.r.q ∧ a.r.s) ∨
  (a.l.g ∧ ¬a.l.p ∧ a.r.p ∧ a.t)

def Log.gamma (a : Log) :=
  (¬a.l.r ∧ a.r.g ∧ ¬a.r.r ∧ ¬a.r.p ∧ ¬a.r.q ∧ ¬a.t) ∨
  (a.l.g ∧ ¬a.l.r ∧ a.l.p ∧ ¬a.r.g ∧ ¬a.r.q ∧ a.r.s) ∨
  (a.l.g ∧ ¬a.l.p ∧ a.r.p ∧ a.t) ∨
  (a.l.g ∧ ¬a.l.r ∧ ¬a.l.p ∧ ¬a.l.q ∧ a.r.r) ∨
  (¬a.l.g ∧ a.l.q ∧ a.l.s ∧ a.r.g ∧ ¬a.r.r ∧ a.r.p)

def Log.barGamma (a : Log) :=
  (¬a.l.p ∧ a.r.q ∧ a.t) ∨
  (¬a.l.g ∧ a.l.p ∧ a.r.g ∧ ¬a.r.p ∧ ¬a.t) ∨
  (¬a.l.g ∧ ¬a.l.p ∧ ¬a.r.g ∧ a.r.p) ∨
  (a.l.g ∧ a.l.p ∧ ¬a.l.q ∧ a.r.p) ∨
  (a.l.g ∧ ¬a.l.r ∧ ¬a.r.g ∧ ¬a.r.q ∧ a.r.s) ∨
  (a.l.r ∧ a.l.p ∧ a.r.p ∧ a.r.q) ∨
  (¬a.l.g ∧ ¬a.l.p ∧ ¬a.l.s ∧ a.r.p ∧ ¬a.r.s) ∨
  (a.l.r ∧ ¬a.l.p ∧ ¬a.r.p) ∨
  (¬a.l.r ∧ a.l.p ∧ ¬a.l.s ∧ ¬a.r.g ∧ a.r.p ∧ ¬a.r.q)

def Log.forward (a b : Log) :=
  (a.alpha ∧ b.rev.barAlpha) ∨ (a.beta ∧ b.rev.barBeta) ∨ (a.gamma ∧ b.rev.barGamma)

def Log.mark (a b : Log) := a.forward b ∨ b.rev.forward a.rev

def Log.divide (x y z : Log) :=
  (x.mark z ∨ z.mark y) ∧ ¬(x.mark z ∧ z.mark y) ∧ ¬ y.mark x ∧ ¬ y.mark z ∧ ¬ z.mark x

end Xinghan.Joint.Fifteen
