import FourteenSilentCutDemand

/-! 在指定割上，开关要求相容当且仅当有同边界、同第一位的适当着色使所有跨簇割边落在 AB 或 CD。 -/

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

def silent (G : Graph V) (g : V → Color) (A : V → Prop) :=
  ∀ x y, test G g A x y → second g x = second g y

def same_boundary (G : Graph V) (Y : Seat → V) (g g₁ : V → Color) :=
  Proper G.edge g₁ ∧ first g = first g₁ ∧ ∀ i, g₁ (Y i) = g (Y i)

theorem sign (u : realizes G (first g) (chosen G g C) h) (e : G.edge x y) :
    second (paint g h) x = second (paint g h) y ↔ (chosen G g C x y ↔ second g x ≠ second g y) := by
  rw [u.2 _ _ e]
  change change (h x) (second g x) = change (h y) (second g y) ↔ _
  rw [equality]
  grind only

theorem solve (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (c : compatible (cut G v) Y g A) :
    ∃ g₁, same_boundary (cut G v) Y g g₁ ∧ silent (cut G v) g₁ A := by
  obtain ⟨C,i,t⟩ := consistent.mp c
  obtain ⟨h,r,u,f,_⟩ := independent m a C
  exact ⟨paint g h,⟨u,rfl,f i⟩,fun _ _ q => (sign r q.1).mpr (t _ _ q)⟩

theorem necessary (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (b : same_boundary (cut G v) Y g g₁) (q : silent (cut G v) g₁ A) :
    compatible (cut G v) Y g A := by
  obtain ⟨C,h,t,k,rfl⟩ := exhaust m a b.1 b.2.1 b.2.2
  exact consistent.mpr ⟨C,t,fun _ _ e => (sign k e.1).mp (q _ _ e)⟩

end Xinghan.Joint.SilentCut
