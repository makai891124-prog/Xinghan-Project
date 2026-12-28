import FourteenGateSumResult

/-! 以图形边缘为横向。沿边换原点，整张平面随坐标架一同转动。两侧各有一整片点簇。 -/

namespace Xinghan.Joint.MovingOrigin

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}

abbrev Point := Int × Int

inductive Place where
  | minus
  | middle
  | plus
  deriving DecidableEq

structure Chart where
  pos : Place
  angle : Color
  deriving DecidableEq

def offset (d : Int) : Place → Int
  | .minus => -d
  | .middle => 0
  | .plus => d

def quadrant (p : Point) : Color :=
  (decide (0 ≤ p.1),decide (0 ≤ p.2))

def shift (o p : Point) : Point := (p.1-o.1,p.2-o.2)

def origin (d : Int) (j : Place) : Point := (offset d j,0)

def tilt (j : Place) (p : Point) : Point :=
  match j with
  | .minus => p
  | .middle => (p.1+p.2,p.2-p.1)
  | .plus => (p.2,-p.1)

def rotate (a : Color) (p : Point) : Point :=
  match a with
  | (true,true) => p
  | (false,true) => (-p.2,p.1)
  | (false,false) => (-p.1,-p.2)
  | (true,false) => (p.2,-p.1)

def frame (c : Chart) (p : Point) := rotate c.angle (tilt c.pos p)
def view (d : Int) (c : Chart) (p : Point) := frame c (shift (origin d c.pos) p)
def report (d : Int) (c : Chart) (p : Point) := quadrant (view d c p)

def upper (d : Int) (p : Point) := -d < p.1 ∧ p.1 < d ∧ d < p.2
def lower (d : Int) (p : Point) := -d < p.1 ∧ p.1 < d ∧ p.2 < -d

def cw (a : Color) : Color := (a.2,!a.1)
def across (a : Color) : Color := (!a.1,!a.2)
def ccw (a : Color) : Color := (!a.2,a.1)

def mate (j : Place) (a : Color) : Color :=
  match j with
  | .minus => cw a
  | .middle => across a
  | .plus => ccw a

def pair (c : Chart) : Color × Color := (c.angle,mate c.pos c.angle)

variable {p q o : Point} {d : Int} {c : Chart}

theorem available (h : 0 < d) :
    upper d (0,2*d) ∧ lower d (0,-2*d) := by
  simp only [upper,lower]
  omega

theorem top (c : Chart) (t : upper d p) : report d c p = c.angle := by
  obtain ⟨j,a,b⟩ := c
  unfold upper at t
  cases j <;> cases a <;> cases b <;>
    simp [report,view,frame,quadrant,origin,offset,shift,tilt,rotate] <;> omega

theorem bottom (c : Chart) (t : lower d p) : report d c p = mate c.pos c.angle := by
  obtain ⟨j,a,b⟩ := c
  unfold lower at t
  cases j <;> cases a <;> cases b <;>
    simp [report,view,frame,quadrant,origin,offset,shift,tilt,rotate,mate,cw,ccw,across] <;> omega

theorem whole (c : Chart) (u : upper d p) (v : lower d q) :
    (report d c p,report d c q) = pair c :=
  Prod.ext (top _ u) (bottom _ v)

end Xinghan.Joint.MovingOrigin
