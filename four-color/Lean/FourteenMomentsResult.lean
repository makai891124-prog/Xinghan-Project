import FourteenMomentsNames

/-! 不指定其余读数，平方和不变已经推出所有逐项函数的总量不变。 -/

namespace Xinghan.Joint.Moments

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

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}

theorem all_weights (m : net G) (h : equal_score G u₁ k)
    (t : tri G x y z) (n : tri G a b c) (f : Int → Int) :
    ((page (extend u₁) x y z).map f).sum = ((page (extend u₁) a b c).map f).sum :=
  sum_eq ((four_terms m h t n).map f)

theorem detect (m : net G) (h : equal_score G u₁ k) (t : tri G x y z)
    (e : (page (extend u₁) x y z).Nodup) : Colorable G.edge :=
  (Wiring.equivalence m).mpr ⟨_,splits (wired h) t e⟩

def objective (G : Graph V) := ∃ (u : V → Int) (k : Int),
  equal_score G u k ∧ ∃ x y z, tri G x y z ∧ (page (extend u) x y z).Nodup

theorem characterization (m : net G) : Colorable G.edge ↔ objective G := by
  constructor
  · rintro ⟨g,a⟩
    obtain ⟨x,y,z,t⟩ := m.start
    exact ⟨_,_,ten a,x,y,z,t,distinct a t⟩
  rintro ⟨_,_,h,_,_,_,t,e⟩
  exact detect m h t e

def target (f : ∀ {V : Type}, Graph V → Prop) := ∀ (V : Type) (G : Graph V) (s : List V),
  Planar G → Supports G s → net G → f G

theorem reduction {f : ∀ {V : Type}, Graph V → Prop}
    (u : ∀ {V : Type} {G : Graph V}, net G → (Colorable G.edge ↔ f G)) :
    FourColor ↔ target @f := by
  rw [four_iff_free]
  exact ⟨fun h V G s a b m => (u m).mp ((Wiring.equivalence m).mpr (h V G s a b m)),
    fun h V G s a b m => (Wiring.equivalence m).mp ((u m).mpr (h V G s a b m))⟩

theorem four_iff_moments : FourColor ↔ target @objective :=
  reduction characterization

end Xinghan.Joint.Moments
