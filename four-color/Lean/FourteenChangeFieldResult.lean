import FourteenChangeFieldPatch

/-! 换一位后，只数新内簇切到的旧流。一个内簇的交数为奇，恰是一份失败证据。 -/

namespace Xinghan.Joint.ChangeField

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
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)
open Xinghan.Joint.ClusterParity
open Xinghan.Joint.OneSeat (binaryGoal single)
variable {ν η : V → Bool}
open Xinghan.Joint.OddFlow

def balancedLoss (G : Graph V) (s : List V) (Y : Seat → V) (D : List (Edge V))
    (W : V → V → Int) (μ η : V → Bool) :=
  ∀ x ∈ s, enclosed G Y (patch μ η) x →
    total D (payment (loss W η) (piece G (patch μ η) x)) % 2 = 0

theorem point (m : sheet G v Y fs) (u : insideList Y fs D)
    (a : routes fs Y D W) (l : stays D μ W) (b : Supports (cut G v) s)
    (i : enclosed (cut G v) Y (patch μ η) x) :
    (oddCount s (degree (cut G v) s) (piece (cut G v) (patch μ η) x) : Int) % 2 =
    total D (payment (loss W η) (piece (cut G v) (patch μ η) x)) % 2 := by
  have t := one_piece i
  rw [← residue,← census m b t.2,a _ t.2,loss_only m u t,payments l]

theorem edit (m : sheet G v Y fs) (u : insideList Y fs D) (a : routes fs Y D W)
    (l : stays D μ W) (b : Supports (cut G v) s) (t : thin fs μ) :
    extendsFirst (cut G v) (patch μ η) ↔
      legal fs μ η ∧ balancedLoss (cut G v) s Y D W μ η := by
  rw [extend_iff m b,patch_rule t]
  apply and_congr_right
  intro _
  unfold balancedInside balancedLoss
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun i => by
    have k := point m u a l b i
    omega

theorem exit (m : sheet G v Y fs) (u : insideList Y fs D) (c : Proper (cut G v).edge g)
    (b : Supports (cut G v) s) :
    Colorable G.edge ↔ ∃ η, single Y (patch (first g) η) ∧ legal fs (first g) η ∧
      balancedLoss (cut G v) s Y D (current fs g) (first g) η := by
  obtain ⟨a,l⟩ := realize m u c
  have t := not_flat c m.shortest.1.1
  constructor
  · intro e
    obtain ⟨ν,k,i⟩ := OneSeat.split m.wheel e
    refine ⟨patch (first g) ν,by rw [patch_twice]; exact k,?_⟩
    apply (edit m u a l b t).mp
    rw [patch_twice]
    exact i
  rintro ⟨η,p,k⟩
  exact OneSeat.fill m.wheel p ((edit m u a l b t).mpr k)

theorem clear (m : sheet G v Y fs) (u : insideList Y fs D) (c : Proper (cut G v).edge g)
    (r : single Y (patch (first g) η)) (k : legal fs (first g) η)
    (p : ∀ x y z w, CyclicFace fs x y z → CyclicFace fs y x w →
      first g x = first g y → η x ≠ η y → g z = g w) : Colorable G.edge := by
  obtain ⟨a,l⟩ := realize m u c
  refine OneSeat.fill m.wheel r (stays_ok m u a ?_ ((patch_rule (not_flat c m.shortest.1.1)).mpr k))
  intro x y i t
  obtain ⟨⟨z,f⟩,⟨w,j⟩⟩ := sidesOf u i
  have e := l x y i t
  exact toggle.mpr ⟨fun _ => Classical.byContradiction fun n =>
    ((live m c f j).mp t).2 (p _ _ _ _ f j e n),fun _ => e⟩

end Xinghan.Joint.ChangeField
