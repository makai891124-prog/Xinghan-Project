import ThirteenFanCombine

/-! 不用查图表。两个次序接到同一对真实实现和它们各自的前驱。 -/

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


theorem TwoInks.complement_rev {v i k : Ink} (pair : TwoInks v i k) (ne : v ≠ A) :
    isA k + isA i = 1 := (Int.add_comm _ _).trans (pair.complement ne)

theorem StarRun.twelfth_impossible (all : P.allCross) (lost : P.bothLost)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (len : (P.star j fs).length = 12) (uz : (cut G v).edge u z)
    (only : ∀ y, P.onBit j y ↔ y = u ∨ y = z)
    (left : run.complete_arm fs u z) (right : run.flip.complete_arm fs z u) :
    False := by
  obtain ⟨y,d,a,w,b,e,i₁,i₂,i₃,i₄,k,other,order⟩ := run.ordered_pair surf links len left right
  let σ : Bits G v x l c := fun _ => p₀
  have flag : σ j = p₀ := rfl
  have flip := flip_label run.ne flag
  obtain ⟨η,r⟩ := (run.k _).mp flip
  obtain ⟨ξ,l⟩ := (run.k' _).mp flag
  have p := run.fix_pivot surf links len left all
  have q := run.flip.fix_pivot surf links len right all
  obtain ⟨_,_,_,_,p'⟩ := p.2
  obtain ⟨_,_,_,_,q'⟩ := q.2
  have pair := run.exchange left.1 right.1 only flag
  have early := P.read_first_three all pair (P.all_live_of_bad run.bad σ)
    (P.all_live_of_bad run.bad _) uz k other (p' _ flag).2.2.1 (q' _ flip).2.2.1
  have late := run.read_last_three lost left.1 right.1 pair uz r l p.1 q.1 k other
  rcases order with ⟨f,b⟩|⟨b,f⟩
  · have pos := run.combine_read (η := η) surf links len left.1 k flag
      (run.progress_forward surf len left.1 k f) early.left late.left
    have neg := run.flip.combine_read (η := ξ) surf links len right.1 other flip
      (run.flip.progress_back surf len right.1 other b) early.right late.right
    exact six_read_impossible pos neg (early.start.complement (by decide))
      (late.start.complement (by decide)) (early.near.complement (by decide))
      (late.far.complement (by decide))
  have pos := run.flip.combine_read (η := ξ) surf links len right.1 other flip
    (run.flip.progress_forward surf len right.1 other f) early.right late.right
  have neg := run.combine_read (η := η) surf links len left.1 k flag
    (run.progress_back surf len left.1 k b) early.left late.left
  exact six_read_impossible pos neg (early.start.complement_rev (by decide))
    (late.start.complement_rev (by decide)) (early.near.complement_rev (by decide))
    (late.far.complement_rev (by decide))

include run

theorem StarRun.not_twelve (all : P.allCross) (lost : P.bothLost)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    (P.star j fs).length ≠ 12 := by
  intro len
  obtain ⟨u,z,_,e,p,k,h⟩ := run.two_fans surf links len
  exact run.twelfth_impossible all lost surf links len e p k h

end Xinghan.Joint
