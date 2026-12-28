import FourteenRepaintResult

/-! 要把一个割上的跨簇边都留在 AB 或 CD，原第二位不同的边要求开，同值的边要求关。 -/

namespace Xinghan.Joint.SilentCut

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}
open Xinghan.Joint.Relative
open Xinghan.Joint.Repaint
open Xinghan.Joint.RootAxis (bd rim_colors)
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Two)

def test (G : Graph V) (g : V → Color) (A : V → Prop) (x y : V) :=
  G.edge x y ∧ first g x ≠ first g y ∧ ¬(A x ↔ A y)

def low (G : Graph V) (g : V → Color) (x y : V) :=
  if first g x then zone G (first g) y else zone G (first g) x

def high (G : Graph V) (g : V → Color) (x y : V) :=
  if first g x then zone G (first g) x else zone G (first g) y

def request (G : Graph V) (g : V → Color) (A : V → Prop) (L M : V → Prop) :=
  ∃ x y, test G g A x y ∧ second g x ≠ second g y ∧ low G g x y = L ∧ high G g x y = M

def compatible (G : Graph V) (Y : Seat → V) (g : V → Color) (A : V → Prop) :=
  quiet G Y g (request G g A) ∧
    ∀ x y, test G g A x y → chosen G g (request G g A) x y → second g x ≠ second g y

def covers (G : Graph V) (Y : Seat → V) (g : V → Color) (A : V → Prop)
    (C : (V → Prop) → (V → Prop) → Prop) :=
  quiet G Y g C ∧ ∀ x y, test G g A x y → (chosen G g C x y ↔ second g x ≠ second g y)

theorem key (k : first g x ≠ first g y) :
    chosen G g C x y ↔ C (low G g x y) (high G g x y) := by
  unfold chosen prescribe low high
  split <;> simp_all

theorem least (a : covers G Y g A C) (u : chosen G g (request G g A) i j) : chosen G g C i j := by
  obtain ⟨x,y,t,r,k,s⟩ := (key u.1).mp u
  rw [key u.1,← k,← s,← key (G := G) (C := C) t.2.1]
  exact (a.2 _ _ t).mpr r

theorem consistent : compatible G Y g A ↔ ∃ C, covers G Y g A C := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨_,q,fun x y t => ⟨h _ _ t,fun w => ?_⟩⟩
    exact (key t.2.1).mpr ⟨x,y,t,w,rfl,rfl⟩
  rintro ⟨C,c⟩
  exact ⟨fun i t => c.1 _ (least c t),fun _ _ a u => (c.2 _ _ a).mp (least c u)⟩

end Xinghan.Joint.SilentCut
