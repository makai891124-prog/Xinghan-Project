import FourteenOriginDiskCenter

/-! 同一张带轮心的三角面表上，所有闭路的检验严格缩到每条边的反向与每张实面。 -/

namespace Xinghan.Joint.OriginDisk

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

def local_test (P : Positions G) (v : V) (Y : Seat → V) (fs : List (Face V)) :=
  Gauge.skew G 4 (edge P) ∧ Gauge.flat fs 4 (edge P) ∧ sections v Y (edge P)

theorem on_map (m : Completion.scene G s v Y fs) (j : local_test P v Y fs) : flat P := by
  obtain ⟨k,t,a⟩ := j
  have n : Gauge.skew (cut G v) 4 (edge P) := fun x y u => k x y u.1
  exact OriginTurn.from_primitive (extend m.wheel k (Gauge.on_disk m 4 (edge P) n t) a)

theorem necessary (m : Completion.scene G s v Y fs) (k : flat P) :
    local_test P v Y fs := by
  refine ⟨OriginTurn.skew k,?_,?_⟩
  · intro x y z t
    obtain ⟨a,b,c⟩ := Shore.read_cyclic m.shortest.1 t
    exact OriginTurn.triangle k a.1 b.1 c.1
  intro i
  exact OriginTurn.triangle k (m.wheel.spoke i) (m.wheel.ring i)
    (G.symm (m.wheel.spoke (Shadow.next i)))

theorem local_iff (m : Completion.scene G s v Y fs) : local_test P v Y fs ↔ flat P :=
  ⟨on_map m,necessary m⟩

theorem coloring (m : Completion.scene G s v Y fs) :
    Colorable G.edge ↔ ∃ P : Positions G, local_test P v Y fs := by
  rw [OriginTurn.iff_flat]
  exact exists_congr fun _ => (local_iff m).symm

theorem exit (m : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ ∃ P : Positions G, local_test P v Y fs :=
  (double_iff m.wheel.rim rfl).trans (coloring m)

theorem four_iff : FourColor ↔
    ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
      (fs : List (Face V)), Completion.scene G s v Y fs →
      ∃ P : Positions G, local_test P v Y fs := by
  rw [Completion.four_iff_exit]
  exact ⟨fun k V G s v Y fs m => (exit m).mp (k V G s v Y fs m),
    fun k V G s v Y fs m => (exit m).mpr (k V G s v Y fs m)⟩

end Xinghan.Joint.OriginDisk
