import ThirteenOffsetTape

/-! 边权从每个端点读取第 0、4、8 帧。按四组条件取并。 -/

namespace Xinghan.Joint.Offset

open Xinghan.Joint.Fourteen (gap off)

def u₁ (x : Tape) :=
  (x 1 ∧ x 6) ∨
  (¬x 0 ∧ x 4 ∧ x 8) ∨
  (off (x 0) (x 1) (x 2) ∧ x 5 ∧ x 9) ∨
  ((¬x 1 ∧ ¬x 2) ∧ off (x 4) (x 5) (x 6) ∧ off (x 8) (x 9) (x 10))

def v₁ (x : Tape) :=
  (x 2 ∧ x 5 ∧ x 9) ∨
  (x 0 ∧ x 6) ∨
  ((x 1 ∨ x 2) ∧ off (x 4) (x 5) (x 6)) ∨
  (x 4 ∧ off (x 8) (x 9) (x 10))

def u₂ (x : Tape) :=
  (x 0 ∧ x 5) ∨
  (x 1 ∧ x 4 ∧ x 10) ∨
  (¬x 2 ∧ (¬x 4 ∧ ¬x 5) ∧ ¬x 10)

def v₂ (x : Tape) :=
  (x 2 ∧ ¬x 5 ∧ off (x 8) (x 9) (x 10)) ∨
  (off (x 0) (x 1) (x 2) ∧ x 5 ∧ x 9)

def u₃ (x : Tape) :=
  (x 1 ∧ x 6) ∨
  (x 4 ∧ x 8) ∨
  (off (x 4) (x 5) (x 6) ∧ x 10)

def v₃ (x : Tape) :=
  (x 2 ∧ x 5 ∧ x 9) ∨
  (off (x 0) (x 1) (x 2) ∧ x 6 ∧ off (x 8) (x 9) (x 10)) ∨
  (off (x 4) (x 5) (x 6) ∧ x 8)

def u₄ (x : Tape) :=
  (x 2 ∧ x 5 ∧ off (x 8) (x 9) (x 10)) ∨
  (x 2 ∧ x 8) ∨
  (x 1 ∧ ¬x 5 ∧ off (x 8) (x 9) (x 10)) ∨
  (off (x 0) (x 1) (x 2) ∧ ¬x 4 ∧ x 9)

def v₄ (x : Tape) :=
  (x 0 ∧ x 4) ∨
  (x 1 ∧ x 5) ∨
  (x 1 ∧ off (x 4) (x 5) (x 6) ∧ ¬off (x 8) (x 9) (x 10))

def arrow (x y : Tape) :=
  (u₁ x ∧ v₁ y) ∨ (u₂ x ∧ v₂ y) ∨ (u₃ x ∧ v₃ y) ∨ (u₄ x ∧ v₄ y)

end Xinghan.Joint.Offset
