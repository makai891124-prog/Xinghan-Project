import ThirteenFanSignals

/-! 两端从 A 排到 D 时方向相反。这来自两张公共面的有向次序和第三点唯一性。 -/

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


theorem StarRun.face_joint (k : run.complete_arm fs u z)
    (l : FanSix fs u z y d a w b e) (r : FanSix fs z u i₁ i₂ i₃ i₄ i₅ i₆) :
    i₁ = e ∧ i₆ = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,front,last⟩ := k
  obtain ⟨ly,_,_,_,_,_,le⟩ := l
  obtain ⟨ri,_,_,_,_,_,rj⟩ := r
  exact ⟨(last _ (cyclic_next ri)).trans (last _ le).symm,
    (front _ (cyclic_next (cyclic_next rj))).trans (front _ ly).symm⟩

theorem StarRun.ordered_pair (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12)
    (k : run.complete_arm fs u z) (m : run.flip.complete_arm fs z u) :
    ∃ y d a w b e i₁ i₂ i₃ i₄,
      P.fixedSix u z y d a w b e ∧ P.fixedSix z u y i₁ i₂ i₃ i₄ e ∧
      ((FanSix fs u z y d a w b e ∧ FanSix fs z u e i₄ i₃ i₂ i₁ y) ∨
       (FanSix fs u z e b w a d y ∧ FanSix fs z u y i₁ i₂ i₃ i₄ e)) := by
  obtain ⟨y,d,a,w,b,e,K,r⟩ := run.ordered_six surf links len k
  obtain ⟨h,i₁,i₂,i₃,i₄,g,H,s⟩ := run.flip.ordered_six surf links len m
  have off : h ≠ e := by
    intro eq
    subst h
    exact nomatch P.chart.separate ((H.yA.2 (fun _ => false)).symm.trans (K.eD.2 _))
  rcases r with r|r <;> rcases s with s|s
  · exact (off (run.face_joint k r s).1).elim
  · obtain ⟨rfl,rfl⟩ := run.face_joint k r s
    exact ⟨_,_,_,_,_,_,_,_,_,_,K,H,.inl ⟨r,s⟩⟩
  · obtain ⟨rfl,rfl⟩ := run.face_joint k r s
    exact ⟨_,_,_,_,_,_,_,_,_,_,K,H,.inr ⟨r,s⟩⟩
  exact (off (run.face_joint k r s).2).elim

end Xinghan.Joint
