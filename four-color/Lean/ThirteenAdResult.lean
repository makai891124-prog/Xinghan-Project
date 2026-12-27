import ThirteenAdJoint

/-! 三块分支的统一必要条件。BC 控制位数接触面，AD 控制位数另一个分量的真实顶点。 -/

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

variable {θ : Bool}


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

def Panel.trackedFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.tenFork Q R ∧
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    (((P.frame a).ad ∧ (b = d ↔ P.rSide a) ∧ P.sharedWall Q R j fs ∧
       Nonempty (AdRun P Q j b d) ∧ Nonempty (AdRun P R j (!b) (!d))) ∨
     (P.outBC j ∧ b ≠ d ∧ P.oppositeContacts Q R j b d ∧
      (P.star j fs).length % 2 = 0 ∧ 14 ≤ (P.star j fs).length ∧
      ∃ run : StarRun P Q R j b d, run.measure fs))

theorem Trio.tracked_control (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (k : P.fourteenFork Q R fs) : P.trackedFork Q R fs := by
  obtain ⟨fork,a,j,b,d,m,on,ret,spec,ad|bc⟩ := k
  · obtain ⟨_,_,pass,again,_⟩ := fork.1
    obtain ⟨⟨run⟩,⟨other⟩⟩ := P.ad_legs Q R bad h.ab h.ac pass again
      (P.ad_sign on ad.1 ad.2) spec
    exact ⟨fork,a,j,b,d,m,on,ret,spec,
      .inl ⟨ad.1,ad.2,run.joint_wall other fill surf,⟨run⟩,⟨other⟩⟩⟩
  exact ⟨fork,a,j,b,d,m,on,ret,spec,.inr bc⟩

theorem Trio.three_tracked (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) :
    P.trackedFork Q R fs ∨ Q.trackedFork R P fs ∨ R.trackedFork P Q fs := by
  rcases h.three_fourteen bad surf links with t|t|t
  · exact .inl (h.tracked_control bad surf fill t)
  · exact .inr (.inl (h.rot.tracked_control bad surf fill t))
  exact .inr (.inr (h.rot.rot.tracked_control bad surf fill t))

def Panel.smallControls (P : Panel G v x l f c) (fs : List (Face V)) :=
  ∀ j a, a ∈ l → P.onBit j a → P.returnsAt j a →
    ((P.frame a).bc → (P.star j fs).length < 14) ∧
    ((P.frame a).ad → ∀ k, P.wallBC j k → ∀ us : List V,
      us.Nodup → (∀ u ∈ us, P.onBit k u) → us.length < 10)

theorem Panel.no_small_controls (h : P.trackedFork Q R fs)
    (check : P.smallControls fs) : False := by
  obtain ⟨_,a,j,b,d,m,on,ret,_,ad|⟨out,_,_,_,bound,_⟩⟩ := h
  · obtain ⟨k,w,us,n,len,z⟩ := Panel.wall_size P ad.2.2.1
    exact Nat.not_lt_of_le len ((check j a m on ret).2 ad.1 k w us n z)
  exact Nat.not_lt_of_le bound ((check j a m on ret).1 (out _ on).1)

theorem Trio.small_double (h : Trio P Q R) (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (a : P.smallControls fs) (b : Q.smallControls fs) (d : R.smallControls fs) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  rcases h.three_tracked bad surf links fill with t|t|t
  · exact Panel.no_small_controls t a
  · exact Panel.no_small_controls t b
  exact Panel.no_small_controls t d

end Xinghan.Joint
