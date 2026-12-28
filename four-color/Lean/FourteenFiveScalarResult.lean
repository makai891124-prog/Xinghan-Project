import FourteenFiveScalarLocal

/-! 四个非零余数还原四个名字。一旦真有一处非零，不再需要任何逐边不等式。 -/

namespace Xinghan.Joint.FiveScalar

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
open Xinghan.Joint.Moments (score equal_score gapValue extend)

def unpack (a : Int) : Color :=
  (decide (2 ≤ a % 5 ∧ a % 5 ≤ 3),decide (3 ≤ a % 5))

theorem one_inverse (e : ¬5 ∣ α) : Moments.weigh (unpack α) % 5 = α % 5 := by
  unfold unpack
  simp only [Moments.weigh]
  split <;> simp_all only [Prod.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega

theorem other_inverse (c : Color) : unpack (Moments.weigh c) = c := by
  obtain ⟨x,y⟩ := c
  cases x <;> cases y <;> rfl

theorem recover (m : net G) (h : light G u₁) (e : nontrivial G u₁) :
    Proper G.edge (unpack ∘ u₁) := by
  intro x y r n
  obtain ⟨z,t⟩ := m.cover _ _ r
  have i := propagate m h e r
  have j := propagate m h e (G.symm r)
  have k : u₁ x % 5 = u₁ y % 5 := by
    rw [← one_inverse i,← one_inverse j]
    exact congrArg (fun c => Moments.weigh c % 5) n
  exact i (collision (h _ _ _ t) k)

theorem make (m : net G) (a : Proper G.edge g) :
    light G (Moments.weigh ∘ g) ∧ nontrivial G (Moments.weigh ∘ g) := by
  constructor
  · intro x y z t
    rw [Moments.ten a _ _ _ t]
    omega
  obtain ⟨x,y,z,t⟩ := m.start
  refine ⟨x,y,t.1,?_⟩
  simp only [Function.comp_apply]
  obtain ⟨i,j⟩ := g x
  cases i <;> cases j <;> simp [Moments.weigh] <;> omega

def homogeneous (G : Graph V) := ∃ u, light G u ∧ nontrivial G u

theorem exact (m : net G) : Colorable G.edge ↔ homogeneous G :=
  ⟨fun ⟨_,a⟩ => ⟨_,make m a⟩,fun ⟨_,h,e⟩ => ⟨_,recover m h e⟩⟩

theorem four_iff_quadratic : FourColor ↔ Moments.target @homogeneous :=
  Moments.reduction exact

end Xinghan.Joint.FiveScalar
