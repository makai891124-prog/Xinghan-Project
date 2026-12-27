import ThirteenFanJoint

/-! 各列从公共 A 点起步后，每步加二或每步减二。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}

variable (run : StarRun P Q R j p₀ q₀)
variable {η : Bits G v x l c'} {ξ : Bits G v x l c''}


def ProgressSix (s y d a w b e : Int) :=
  (d-y-s)%6 = 0 ∧ (a-d-s)%6 = 0 ∧ (w-a-s)%6 = 0 ∧
  (b-w-s)%6 = 0 ∧ (e-b-s)%6 = 0

def StarRun.progress (s : Int) (u y d a w b e : V) :=
  ProgressSix s (run.slope u y) (run.slope u d) (run.slope u a)
    (run.slope u w) (run.slope u b) (run.slope u e)

theorem StarRun.progress_forward (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (o : run.site fs u)
    (k : P.fixedSix u z y d a w b e) (order : FanSix fs u z y d a w b e) :
    run.progress 2 u y d a w b e := by
  obtain ⟨_,l,m,n,r,s,_⟩ := order
  have ay := P.fixed_outer k.yA (.inl rfl)
  have aa := P.fixed_outer k.aA (.inl rfl)
  have ab := P.fixed_outer k.bA (.inl rfl)
  have dd := P.fixed_outer k.dD (.inr rfl)
  have dw := P.fixed_outer k.wD (.inr rfl)
  have de := P.fixed_outer k.eD (.inr rfl)
  exact ⟨(run.slope_step surf len o l ay dd).2.2,(run.slope_step surf len o m dd aa).2.2,
    (run.slope_step surf len o n aa dw).2.2,(run.slope_step surf len o r dw ab).2.2,
    (run.slope_step surf len o s ab de).2.2⟩

theorem StarRun.progress_back (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (o : run.site fs u)
    (k : P.fixedSix u z y d a w b e) (order : FanSix fs u z e b w a d y) :
    run.progress (-2) u y d a w b e := by
  obtain ⟨_,l,m,n,r,s,_⟩ := order
  have ay := P.fixed_outer k.yA (.inl rfl)
  have aa := P.fixed_outer k.aA (.inl rfl)
  have ab := P.fixed_outer k.bA (.inl rfl)
  have dd := P.fixed_outer k.dD (.inr rfl)
  have dw := P.fixed_outer k.wD (.inr rfl)
  have de := P.fixed_outer k.eD (.inr rfl)
  have rev {i j : Int} (h : (i-j-2) % 6 = 0) : (j-i-(-2))%6 = 0 := by omega
  exact ⟨rev (run.slope_step surf len o s dd ay).2.2,rev (run.slope_step surf len o r aa dd).2.2,
    rev (run.slope_step surf len o n dw aa).2.2,rev (run.slope_step surf len o m ab dw).2.2,
    rev (run.slope_step surf len o l de ab).2.2⟩

theorem ReadA.move {m n i : Int} (h : ReadA m i) (eq : (n-m)%6=0) : ReadA n i := by
  unfold ReadA at *
  omega

theorem ReadD.move {m n i : Int} (h : ReadD m i) (eq : (n-m)%6=0) : ReadD n i := by
  unfold ReadD at *
  omega

end Xinghan.Joint
