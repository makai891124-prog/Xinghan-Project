import ThirteenOffsetCurl

/-! 相隔三步的两次十步记录。三角形的三个顶点保留各自的十七个布尔读数。 -/

namespace Xinghan.Joint.Stitch

open Xinghan.Joint.Fourteen (gap off)

open Xinghan.Joint.Offset (Tape sparse root edge)


def first (x : Tape) := x 1 ∨ x 2
def later (x : Tape) := x 4 ∨ x 5
def near (x : Tape) := root (x 0) (x 1) (x 2) (x 3)
def far (x : Tape) := root (x 3) (x 4) (x 5) (x 6)

def regular (x : Tape) :=
  sparse x ∧
  (first x ↔ (x 11 ∨ x 12)) ∧
  (later x ↔ (x 14 ∨ x 15)) ∧
  (near x ↔ root (x 10) (x 11) (x 12) (x 13)) ∧
  (near x → (x 3 ↔ x 13)) ∧
  (far x ↔ root (x 13) (x 14) (x 15) (x 16)) ∧
  (far x → (x 6 ↔ x 16))

def apart (x y : Tape) := ¬((first x ↔ first y) ∧ (later x ↔ later y))

def away (x : Tape) := ¬near x ∧ ¬far x

def scene (x y z : Tape) :=
  away x ∧ away y ∧ away z ∧ apart x y ∧ apart y z ∧ apart z x

structure face (x y z : Tape) : Prop where
  a : regular x
  b : regular y
  c : regular z
  d : edge x y
  e : edge y z
  f : edge z x

variable {x y z : Tape}

theorem face.turn (h : face x y z) : face y z x :=
  ⟨h.b,h.c,h.a,h.e,h.f,h.d⟩

theorem face.rev (h : face x y z) : face x z y :=
  ⟨h.a,h.c,h.b,h.f.flip,h.e.flip,h.d.flip⟩

theorem scene.turn (h : scene x y z) : scene y z x :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.2.1⟩

theorem scene.rev (h : scene x y z) : scene x z y := by
  unfold scene apart at *
  grind only

end Xinghan.Joint.Stitch
