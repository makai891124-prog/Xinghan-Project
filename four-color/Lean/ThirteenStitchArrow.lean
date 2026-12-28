import ThirteenStitchCarry

/-! 三步错位的有向边标记。由同一点十七项读数给出。 -/

namespace Xinghan.Joint.Stitch

open Xinghan.Joint.Fourteen (gap off)

open Xinghan.Joint.Offset (Tape sparse root edge)

def u₁ (x : Tape) :=
  (x 0 ∧ ¬x 4) ∨
  (later x ∧ ¬off (x 2) (x 3) (x 4) ∧ ¬x 0 ∧ ¬off (x 12) (x 13) (x 14))

def v₁ (x : Tape) :=
  (off (x 9) (x 10) (x 11) ∧ x 1 ∧ x 5) ∨
  (x 3 ∧ x 9 ∧ ¬x 6)

def u₂ (x : Tape) :=
  (off (x 12) (x 13) (x 14) ∧ x 4 ∧ x 8) ∨
  (x 3 ∧ x 7 ∧ ¬x 10)

def v₂ (x : Tape) :=
  (first x ∧ ¬off (x 2) (x 3) (x 4) ∧ ¬x 6 ∧ ¬off (x 12) (x 13) (x 14)) ∨
  (x 6 ∧ ¬x 12)

def u₃ (x : Tape) :=
  (x 6 ∧ x 12) ∨
  (x 4 ∧ x 9) ∨
  (off (x 12) (x 13) (x 14) ∧ later x ∧ ¬x 7 ∧ ¬x 9) ∨
  (near x ∧ ¬x 4 ∧ ¬off (x 6) (x 7) (x 8) ∧ ¬far x)

def v₃ (x : Tape) :=
  (x 2 ∧ x 5 ∧ ¬x 8 ∧ ¬off (x 12) (x 13) (x 14)) ∨
  (x 6 ∧ x 11) ∨
  (x 4 ∧ x 8 ∧ ¬off (x 12) (x 13) (x 14)) ∨
  (x 5 ∧ x 9)

def u₄ (x : Tape) :=
  (x 0 ∧ x 5) ∨
  (x 8 ∧ x 12 ∧ ¬off (x 2) (x 3) (x 4)) ∨
  (x 11 ∧ x 14 ∧ ¬x 8 ∧ ¬off (x 2) (x 3) (x 4)) ∨
  (x 7 ∧ x 11)

def v₄ (x : Tape) :=
  (x 0 ∧ x 4) ∨
  (x 7 ∧ x 12) ∨
  (x 1 ∧ ¬x 4 ∧ ¬x 7 ∧ ¬x 9) ∨
  (far x ∧ ¬x 12 ∧ ¬off (x 8) (x 9) (x 10) ∧ ¬near x)

def arrow (x y : Tape) :=
  (u₁ x ∧ v₁ y) ∨ (u₂ x ∧ v₂ y) ∨ (u₃ x ∧ v₃ y) ∨ (u₄ x ∧ v₄ y)

end Xinghan.Joint.Stitch
