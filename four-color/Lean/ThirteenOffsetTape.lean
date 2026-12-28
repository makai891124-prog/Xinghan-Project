import ThirteenFourteenRead

/-! 十步分组两次重合，相距四步。按 C、B 初值和从第 0 到第 14 帧的 D 读数记录每个点。 -/

namespace Xinghan.Joint.Offset

open Xinghan.Joint.Fourteen (gap off)

abbrev Tape := Nat → Prop

def sparse (x : Tape) :=
  gap (x 0) (x 1) (x 2) ∧
  gap (x 1) (x 2) (x 3) ∧
  gap (x 2) (x 3) (x 4) ∧
  gap (x 3) (x 4) (x 5) ∧
  gap (x 4) (x 5) (x 6) ∧
  gap (x 5) (x 6) (x 7) ∧
  gap (x 6) (x 7) (x 8) ∧
  gap (x 7) (x 8) (x 9) ∧
  gap (x 8) (x 9) (x 10) ∧
  gap (x 9) (x 10) (x 11) ∧
  gap (x 10) (x 11) (x 12) ∧
  gap (x 11) (x 12) (x 13) ∧
  gap (x 12) (x 13) (x 14) ∧
  gap (x 13) (x 14) (x 15) ∧
  gap (x 14) (x 15) (x 16)

def root (a b c d : Prop) := (off a b c ∧ off b c d) ∨ (a ∧ d)

def intact (x : Tape) :=
  ((x 0 ∨ x 1) ↔ (x 10 ∨ x 11)) ∧
  ((x 4 ∨ x 5) ↔ (x 14 ∨ x 15)) ∧
  (root (x 3) (x 4) (x 5) (x 6) ↔ root (x 13) (x 14) (x 15) (x 16)) ∧
  (root (x 3) (x 4) (x 5) (x 6) → (x 6 ↔ x 16))

def clear (x y : Tape) :=
  ¬(x 0 ∧ y 0) ∧
  ¬(x 1 ∧ y 1) ∧
  ¬(x 2 ∧ y 2) ∧
  ¬(x 3 ∧ y 3) ∧
  ¬(x 4 ∧ y 4) ∧
  ¬(x 5 ∧ y 5) ∧
  ¬(x 6 ∧ y 6) ∧
  ¬(x 7 ∧ y 7) ∧
  ¬(x 8 ∧ y 8) ∧
  ¬(x 9 ∧ y 9) ∧
  ¬(x 10 ∧ y 10) ∧
  ¬(x 11 ∧ y 11) ∧
  ¬(x 12 ∧ y 12) ∧
  ¬(x 13 ∧ y 13) ∧
  ¬(x 14 ∧ y 14) ∧
  ¬(x 15 ∧ y 15) ∧
  ¬(x 16 ∧ y 16)

def separated (x y : Tape) :=
  ¬(off (x 0) (x 1) (x 2) ∧ off (y 0) (y 1) (y 2)) ∧
  ¬(off (x 1) (x 2) (x 3) ∧ off (y 1) (y 2) (y 3)) ∧
  ¬(off (x 2) (x 3) (x 4) ∧ off (y 2) (y 3) (y 4)) ∧
  ¬(off (x 3) (x 4) (x 5) ∧ off (y 3) (y 4) (y 5)) ∧
  ¬(off (x 4) (x 5) (x 6) ∧ off (y 4) (y 5) (y 6)) ∧
  ¬(off (x 5) (x 6) (x 7) ∧ off (y 5) (y 6) (y 7)) ∧
  ¬(off (x 6) (x 7) (x 8) ∧ off (y 6) (y 7) (y 8)) ∧
  ¬(off (x 7) (x 8) (x 9) ∧ off (y 7) (y 8) (y 9)) ∧
  ¬(off (x 8) (x 9) (x 10) ∧ off (y 8) (y 9) (y 10)) ∧
  ¬(off (x 9) (x 10) (x 11) ∧ off (y 9) (y 10) (y 11)) ∧
  ¬(off (x 10) (x 11) (x 12) ∧ off (y 10) (y 11) (y 12)) ∧
  ¬(off (x 11) (x 12) (x 13) ∧ off (y 11) (y 12) (y 13)) ∧
  ¬(off (x 12) (x 13) (x 14) ∧ off (y 12) (y 13) (y 14)) ∧
  ¬(off (x 13) (x 14) (x 15) ∧ off (y 13) (y 14) (y 15)) ∧
  ¬(off (x 14) (x 15) (x 16) ∧ off (y 14) (y 15) (y 16))

def regular (x : Tape) := sparse x ∧ intact x
def edge (x y : Tape) := clear x y ∧ separated x y

structure face (x y z : Tape) : Prop where
  a : regular x
  b : regular y
  c : regular z
  d : edge x y
  e : edge y z
  f : edge z x

end Xinghan.Joint.Offset
