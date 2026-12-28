import FourteenRepaintFace

/-! 任意簇对选项同时实现。固定外圈颜色等价于固定圈边的相对选项再固定一处零点。 -/

namespace Xinghan.Joint.Repaint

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

def chosen (G : Graph V) (g : V → Color) (C : (V → Prop) → (V → Prop) → Prop) :=
  prescribe G (first g) C

def quiet (G : Graph V) (Y : Seat → V) (g : V → Color) (C : (V → Prop) → (V → Prop) → Prop) :=
  ∀ i, ¬ chosen G g C (Y i) (Y (Shadow.next i))

theorem pin (w : Fixed.Wheel G v Y) (t : realizes (cut G v) μ F h) (k : h (Y .p) = false) :
    (∀ i, ¬ F (Y i) (Y (Shadow.next i))) ↔ (∀ i, h (Y i) = false) := by
  constructor
  · intro n
    have e (i) : h (Y i) = h (Y (Shadow.next i)) :=
      Classical.byContradiction fun u => n _ ((t.2 _ _ (w.edge i)).mpr u)
    have l := e .p
    have r := e .q
    have u := e .r
    have f := e .s
    intro i
    cases i <;> simp only [Shadow.next] at * <;> grind only
  intro a i j
  apply (t.2 _ _ (w.edge i)).mp j
  rw [a,a]

theorem independent (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (C : (V → Prop) → (V → Prop) → Prop) :
    ∃ h, realizes (cut G v) (first g) (chosen (cut G v) g C) h ∧
      Proper (cut G v).edge (paint g h) ∧
      (quiet (cut G v) Y g C → ∀ i, paint g h (Y i) = g (Y i)) ∧
      ∀ x y z, CyclicFace fs x y z → report (observed (paint g h)) x y z =
        if hit (chosen (cut G v) g C) x y z then -report (observed g) x y z
        else report (observed g) x y z := by
  obtain ⟨h,k,t⟩ := free m (first g) C (Y .p)
  exact ⟨h,t,valid a t,fun q i => fixed g ((pin m.wheel t k).mp q i),
    fun _ _ _ f => report_rule m.shortest.1.1 a t f⟩

end Xinghan.Joint.Repaint
