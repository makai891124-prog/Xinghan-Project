import FourteenSilentCutCriterion

/-! 当所有同块选择都受到阻挡，任一分离 Q 与 T 的割都留下实边上的冲突。 -/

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

def rim_conflict (G : Graph V) (Y : Seat → V) (g : V → Color) (A : V → Prop) :=
  ∃ i, chosen G g (request G g A) (Y i) (Y (Shadow.next i))

def pair_conflict (G : Graph V) (g : V → Color) (A : V → Prop) :=
  ∃ x y z w, test G g A x y ∧ test G g A z w ∧ second g x ≠ second g y ∧ second g z = second g w ∧
    low G g x y = low G g z w ∧ high G g x y = high G g z w

theorem conflict : ¬compatible G Y g A ↔ rim_conflict G Y g A ∨ pair_conflict G g A := by
  constructor
  · intro t
    by_cases n : rim_conflict G Y g A
    · exact .inl n
    right
    apply Classical.byContradiction
    intro f
    apply t
    refine ⟨fun i h => n ⟨i,h⟩,?_⟩
    intro z w k u e
    obtain ⟨x,y,d,r,a,b⟩ := (key k.2.1).mp u
    exact f ⟨x,y,z,w,d,k,r,e,a,b⟩
  rintro (⟨i,n⟩|⟨x,y,z,w,d,k,r,e,a,b⟩) t
  · exact t.1 _ n
  exact t.2 _ _ k ((key k.2.1).mpr ⟨x,y,d,r,a,b⟩) e

theorem all_cuts (m : sheet G v Y fs) (a : Panel G v Y l tones g) :
    ¬breakable G v Y g ↔ ∀ A, A (Y .q) → ¬ A (Y .t) →
    rim_conflict (cut G v) Y g A ∨ pair_conflict (cut G v) g A := by
  rw [← criterion m a]
  exact ⟨fun h A q t => conflict.mp fun c => h ⟨A,q,t,c⟩,
    fun h ⟨A,q,t,c⟩ => conflict.mpr (h A q t) c⟩

theorem wins (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (t : good_cut (cut G v) Y g) : DoubleUse G v := by
  obtain ⟨g₁,k,r⟩ := (criterion m a).mp t
  have p : Panel G v Y l tones g₁ :=
    ⟨a.wheel,a.finite,k.1,⟨a.chart.separate,
      fun i => (k.2.2 (Shadow.atSeat .p i)).trans (a.chart.read i)⟩,a.pair⟩
  exact Classical.byContradiction fun n => r (RootCurrent.locations p n).back

theorem witnesses (m : sheet G v Y fs) (a : Panel G v Y l tones g)
    (bad : ¬DoubleUse G v) (q : A (Y .q)) (t : ¬A (Y .t)) :
    rim_conflict (cut G v) Y g A ∨ pair_conflict (cut G v) g A :=
  conflict.mp fun c => bad (wins m a ⟨_,q,t,c⟩)

end Xinghan.Joint.SilentCut
