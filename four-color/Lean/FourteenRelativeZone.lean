import FourteenRelativeIntegral

/-! 一簇是同一读数下的一个连通分量。所有决定只在真实相邻的簇对上取值。 -/

namespace Xinghan.Joint.Relative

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

def zone (G : Graph V) (μ : V → Bool) (x : V) :=
  Walk G.edge (fun u => μ u = μ x) x

theorem refl (G : Graph V) (μ : V → Bool) (x : V) : zone G μ x x := .start rfl

theorem shared (e : G.edge x y) (k : μ x = μ y) : zone G μ x = zone G μ y := by
  funext i
  apply propext
  have t : zone G μ x y := .step (.start rfl) (.inl e) k.symm
  unfold zone at *
  rw [← k]
  exact ⟨fun h => (reverse_walk t).append h,fun h => t.append h⟩

theorem same (a : realizes G μ F h) (t : zone G μ x y) : h x = h y := by
  induction t with
  | start => rfl
  | @step i j w k e ih =>
    have b := k.elim id (fun u => G.symm u)
    exact ih.trans (a.1 i j b (w.ends.trans e.symm))

theorem same_on (a : realizes G μ F h) (t : zone G μ x = zone G μ y) : h x = h y := by
  apply same a
  rw [t]
  exact refl _ _ _

def prescribe (G : Graph V) (μ : V → Bool) (C : (V → Prop) → (V → Prop) → Prop) (x y : V) :=
  μ x ≠ μ y ∧ if μ x then C (zone G μ y) (zone G μ x) else C (zone G μ x) (zone G μ y)

theorem prescription (f : validFaces G fs) (μ : V → Bool)
    (C : (V → Prop) → (V → Prop) → Prop) : localRule G fs μ (prescribe G μ C) := by
  constructor
  · intro x y _
    have i := Bool.eq_false_or_eq_true (μ x)
    have j := Bool.eq_false_or_eq_true (μ y)
    unfold prescribe
    grind only
  · exact fun _ _ _ t => t.1
  intro x y z t i j
  have b := shared (tri_edges f t).2.1 (bit_unique i j)
  unfold prescribe
  rw [b,bit_unique i j]

theorem free (m : sheet G v Y fs) (μ : V → Bool) (C : (V → Prop) → (V → Prop) → Prop)
    (z : V) : ∃ h, h z = false ∧ realizes (cut G v) μ (prescribe (cut G v) μ C) h :=
  (equivalence m z).mp (prescription m.shortest.1.1 μ C)

end Xinghan.Joint.Relative
