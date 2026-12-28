import FourteenLocalPositionFace

/-! 从实际面表读出原点位置的局部选择规则。全部约束中没有给区域预涂颜色。 -/

namespace Xinghan.Joint.LocalPosition

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

open OriginAtlas (Space joined aligned coherent cluster)

open OriginWalk (Positions Trace returns paired base sources start carries)
variable {P : Positions G}

open OriginTurn (Sum flat edge charge)
open Xinghan.Ten (Face)
open Xinghan.Shadow (Seat)
variable {Y : Seat → V} {fs : List (Face V)} {H : V → V → Int} {b₀ : V → Int}

variable {a₀ a₁ a₂ : Place}

def inside (P : Positions G) (fs : List (Face V)) :=
  ∀ x y z, CyclicFace fs x y z →
    ∀ (a : G.edge x y) (b : G.edge y z) (c : G.edge z x),
    condition (P x y a) (P y z b) (P z x c)

def around (P : Positions G) (m : Fixed.Wheel G v Y) :=
  ∀ i, condition (P v (Y i) (m.spoke i))
    (P (Y i) (Y (Shadow.next i)) (m.ring i))
    (P (Y (Shadow.next i)) v (G.symm (m.spoke (Shadow.next i))))

def ready (P : Positions G) (m : Completion.scene G s v Y fs) :=
  OriginWalk.paired P ∧ inside P fs ∧ around P m.wheel

theorem test (m : Completion.scene G s v Y fs) :
    ready P m ↔ OriginDisk.local_test P v Y fs := by
  unfold ready OriginDisk.local_test
  rw [LocalPosition.across]
  constructor
  · rintro ⟨k,t,h⟩
    refine ⟨k,?_,?_⟩
    · intro x y z j
      obtain ⟨a,b,c⟩ := Shore.read_cyclic m.shortest.1 j
      exact (three P a.1 b.1 c.1).mpr (t x y z j a.1 b.1 c.1)
    intro i
    exact (three P (m.wheel.spoke i) (m.wheel.ring i)
      (G.symm (m.wheel.spoke (Shadow.next i)))).mpr (h i)
  rintro ⟨k,t,h⟩
  refine ⟨k,fun x y z j a b c => (three P a b c).mp (t x y z j),?_⟩
  intro i
  exact (three P (m.wheel.spoke i) (m.wheel.ring i)
    (G.symm (m.wheel.spoke (Shadow.next i)))).mp (h i)

theorem loops (m : Completion.scene G s v Y fs) :
    ready P m ↔ OriginWalk.returns P :=
  (test m).trans ((OriginDisk.local_iff m).trans OriginTurn.zero_iff)

theorem four_iff : FourColor ↔
    ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
      (fs : List (Face V)) (m : Completion.scene G s v Y fs),
      ∃ P : Positions G, ready P m := by
  rw [OriginDisk.four_iff]
  exact ⟨fun k V G s v Y fs m => (exists_congr fun _ => test m).mpr (k V G s v Y fs m),
    fun k V G s v Y fs m => (exists_congr fun _ => test m).mp (k V G s v Y fs m)⟩

end Xinghan.Joint.LocalPosition
