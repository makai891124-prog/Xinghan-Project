import ThirteenInnerMeet

/-! 两个端点方向、两处不同的第三点和两条连接路。量词先取位置，再遍历全部实现与路径。 -/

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

variable {m : K G v x l c'} {β γ : Bool}


def Panel.pairedGaps (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (m : K G v x l c') (fs : List (Face V)) :=
  ∃ a b d u z w, P.innerFace Q j k fs a b d ∧ P.markB a = 0 ∧
    P.innerFace Q j k fs u z w ∧ P.markB u = 1 ∧ d ≠ w ∧
    Walk (cut G v).edge (P.inward j) d w ∧ Walk (cut G v).edge (Q.onBit m) d w ∧
    P.crossGap Q d w

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.paired_gaps (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∃ m β γ, Q.outBC m ∧ run.anti k m β γ ∧
      (∀ a b d, P.innerFace Q j k fs a b d → Q.onBit m d) ∧ P.pairedGaps Q j k m fs := by
  obtain ⟨m,β,γ,out,anti,all⟩ := run.one_middle wall surf
  obtain ⟨a,b,d,t,p,_⟩ := run.inner_at 0 (.inl rfl) wall surf
  obtain ⟨u,z,w,y,q,_⟩ := run.inner_at 1 (.inr rfl) wall surf
  obtain ⟨ne,g⟩ := run.cross_gap wall surf t y (by omega)
  exact ⟨m,β,γ,out,anti,all,a,b,d,u,z,w,t,p,y,q,ne,run.same_walk wall surf t y,
    Q.tag_walk (all _ _ _ t) (all _ _ _ y),g⟩

def Panel.allFlip (P : Panel G v x l f c) (k : K G v x l c) :=
  ∀ σ, ∃ τ, P.send (P.half σ) = P.start τ ∧ τ k = !(σ k)

include run in
theorem AdRun.row_flip (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (σ : Bits G v x l c) (h : σ j = p₀) :
    ∃ τ, P.send (P.half σ) = P.start τ ∧ τ k = !(σ k) := by
  obtain ⟨η,rfl⟩ := (run.h σ).mp h
  refine ⟨run.κ η,?_,run.wall_flip wall surf η⟩
  rw [run.go.1 η]
  exact run.go.2.1 η

include run in
theorem AdRun.all_flip (other : AdRun P R j (!p₀) (!q₀)) (wall : P.wallBC j k)
    (surf : Surface (cut G v).edge x fs) : P.allFlip k := by
  intro σ
  by_cases t : σ j = p₀
  · exact run.row_flip wall surf σ t
  exact other.row_flip wall surf σ (Bool.eq_not_of_ne t)
end Xinghan.Joint
