import Mathlib
namespace Xinghan.Box

def legal (u v y x S T R : ℝ) : Prop :=
  let t := 1 - x - u - v
  let s := 1 - x - y
  S ≤ t ∧ t ≤ T ∧ 1/3 < t ∧ R ≤ s ∧ 1/3 < s ∧
  t/2 < y ∧ y < 2*t/3 ∧ s/3 < u ∧ u < s/2 ∧
  (s-u)/3 < v ∧ v < 2*(s-u)/3 ∧ 1/2 < x+y ∧ 1/2 < x+u+v

variable {a b c b' x y : ℝ}
def A (a : ℝ) := 0.100 ≤ a ∧ a ≤ 0.133
def B (b : ℝ) := 0.150 ≤ b ∧ b ≤ 0.1655
def C (c : ℝ) := 0.170 ≤ c ∧ c ≤ 0.194
def X (x : ℝ) := 0.331 ≤ x ∧ x ≤ 0.3311

theorem first (ha : A a) (hb : B b) (hx : X x) (hy : 0.2195 ≤ y ∧ y ≤ 0.236) :
    legal b a y x 0.3704 0.419 0.4329 ∧ 2*0.133 + 0.001 < 1 - x - y - b := by
  unfold A B X at *
  simp only [legal]
  constructor
  · repeat' apply And.intro
    all_goals linarith
  · linarith

theorem second (ha : A a) (hc : C c) (hx : X x) (hy : 0.200 ≤ y ∧ y ≤ 0.208) :
    legal c a y x 0.3419 0.399 0.4609 ∧ 2*0.133 + 0.0008 < 1 - x - y - c := by
  unfold A C X at *
  simp only [legal]
  constructor
  · repeat' apply And.intro
    all_goals linarith
  · linarith

theorem third (hb : B b) (hb' : B b') (hx : X x) (hy : 0.2195 ≤ y ∧ y ≤ 0.225) :
    legal b b' y x 0.3379 0.369 0.4439 ∧ 1 - x - y - b < 2*0.150 - 0.0004 := by
  unfold B X at *
  simp only [legal]
  constructor
  · repeat' apply And.intro
    all_goals linarith
  · linarith

theorem short (ha : A a) (hb : B b) (hb' : B b') (hc : C c) (hx : X x) :
    1/2 < c+x ∧ b+x < 1/2 ∧ a+x < 1/2 ∧
    x + 2/3 < 0.998 ∧ a+c + 2/3 < 0.998 ∧
    a+b + 2/3 < 0.998 ∧ b+b' + 2/3 < 0.998 := by
  unfold A B C X at *
  repeat' apply And.intro
  all_goals linarith

end Xinghan.Box
