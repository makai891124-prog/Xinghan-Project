import ThirteenAdFive

/-! 五级读数与另一项交替的二值读数合成十级读数。
每条闭走都给定一个整数。任选一个级间切口都读出同一整数。 -/

namespace Xinghan.Joint

variable {V : Type} {R : V → V → Prop} {W : V → V → Int}
  {F M : V → Int} {a b : V} {es : List (V × V)}

def OneTick (x : Int) := x = 1 ∨ x = -1

structure LiftFive (R : V → V → Prop) (W : V → V → Int) (F M : V → Int) : Prop where
  tick : ∀ a b, R a b → OneTick (5 * W a b + F b - F a)
  pair : ∀ a b, R a b → OneTick (M a - M b)

def raiseBy (F M : V → Int) (a : V) : Int := (F a - M a) % 2

def liftTen (F M : V → Int) (a : V) : Int := F a + 5 * raiseBy F M a

def edgeTurn (W : V → V → Int) (F M : V → Int) (a b : V) : Int :=
  (W a b + raiseBy F M a - raiseBy F M b) / 2

theorem LiftFive.identities (h : LiftFive R W F M) (e : R a b) :
    2 * edgeTurn W F M a b = W a b + raiseBy F M a - raiseBy F M b ∧
    10 * edgeTurn W F M a b + liftTen F M b - liftTen F M a =
      5 * W a b + F b - F a := by
  have t := h.tick a b e
  have p := h.pair a b e
  unfold OneTick at t p
  simp only [edgeTurn,liftTen,raiseBy]
  omega

theorem LiftFive.step (h : LiftFive R W F M) (e : R a b) :
    OneTick (10 * edgeTurn W F M a b + liftTen F M b - liftTen F M a) :=
  (h.identities e).2.symm ▸ h.tick a b e

theorem LiftFive.sum (h : LiftFive R W F M) (t : Travel R a b es) :
    2 * lineSum (edgeTurn W F M) es = lineSum W es + raiseBy F M a - raiseBy F M b := by
  induction t with
  | here => simp [lineSum]
  | next e _ ih =>
    have := (h.identities e).1
    rw [line_cons,line_cons]
    omega

theorem LiftFive.bound (h : LiftFive R W F M) (t : Travel R a b es) :
    let z := 5 * lineSum W es + F b - F a;
    -(es.length : Int) ≤ z ∧ z ≤ es.length := by
  induction t with
  | here => simp [lineSum]
  | next e _ ih =>
    have v := h.tick _ _ e
    unfold OneTick at v
    rw [line_cons,List.length_cons]
    omega

end Xinghan.Joint
