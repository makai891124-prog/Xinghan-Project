import FifteenTripleFloor

/-!
先让两侧各自取最便宜的非零样本。如果总数已回返且所有最低价配对都相消，再贵的内部选择也无法省下必须增加的三点。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {j k : P} {a b' : Nat}

open Mode

theorem no_gain (p : Join s t f g v) (l : Least s f v a) (r : Least t g v b')
    (w : Locked s t f g v a b') (h : score (f++g) d ≠ 0) :
    a+b'+3 ≤ mass (names (f++g)) d := by
  obtain ⟨u,y⟩ := needed p h
  have x := l.lower d u
  have z := r.lower d y
  have m := multiple h
  have o := split_cost p d
  have b₀ := w.1
  apply Classical.byContradiction
  intro bad
  have i : mass s d=a := by omega
  have j : mass t d=b' := by omega
  have c : cost (face v d)=0 := by omega
  have q := w.2 _ _ ⟨d,i,(exp_unpack u).symm⟩ ⟨d,j,(exp_unpack y).symm⟩
  rw [computed p (exp_unpack u).symm (exp_unpack y).symm,q,blank_cost _ c] at h
  simp [hit,show -P.z=P.z from rfl,pz] at h

theorem extra (k : Nat) (r j : P) (m : k%3=dots r) :
    k+toll r j = if k%3=0 ∧ j=.z then k+3 else target k := by
  unfold target toll
  cases r <;> cases j <;> simp [dots] at m <;>
    simp [dots,show -P.z=P.z from rfl,show -P.a=P.b from rfl,show -P.b=P.a from rfl,m] <;> omega

theorem exact_cost (p : Join s t f g v)
    (u : sample s f v d = exp j) (y : sample t g v b = exp k)
    (l : mass s d = a) (r : mass t b = b') :
    mass (names (f++g)) (repair v s t f g d b) =
      if (a+b')%3=0 ∧ j+k=.z then a+b'+3 else target (a+b') := by
  rw [(build p u y).2,extra _ _ _ (cut_mod s t d b),l,r]

theorem no_overpay (p : Join s t f g v) (l : Least s f v a) (r : Least t g v b')
    (u : sample s f v d = exp j) (y : sample t g v b = exp k)
    (x : mass s d = a) (z : mass t b = b')
    (a' : (a+b')%3=0 → j+k=.z → Locked s t f g v a b') :
    Cheapest (f++g) (repair v s t f g d b) := by
  refine ⟨(build p u y).1,?_⟩
  intro e h
  rw [exact_cost p u y x z]
  split
  next t' => exact no_gain p l r (a' t'.1 t'.2) h
  exact base_bound p l r h

end Xinghan.Marked.Triple
