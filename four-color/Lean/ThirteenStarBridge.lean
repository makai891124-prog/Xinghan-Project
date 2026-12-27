import ThirteenStarCut

/-! 控制边两侧的两个第三点兼为两端的外邻点，且初色分别固定。 -/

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


def CoupledFaces (fs : List (Face V)) (u z a d : V) :=
  (CyclicFace fs u z a ∧ CyclicFace fs u d z) ∨
  (CyclicFace fs u a z ∧ CyclicFace fs u z d)

def Panel.commonAD (P : Panel G v x l f c) (fs : List (Face V)) (u z a d : V) :=
  CoupledFaces fs u z a d ∧ P.constant_neighbor u a A ∧ P.constant_neighbor z a A ∧
    P.constant_neighbor u d D ∧ P.constant_neighbor z d D

variable (run : StarRun P Q R j p₀ q₀)

theorem StarRun.common (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (k : run.complete_arm fs u z) :
    ∃ a d, P.commonAD fs u z a d := by
  obtain ⟨p,q,a,b,d,e,g,h,⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩,ent,_,_⟩ := k
  have get (y : V) (m : (y,u) ∈ [(a,u),(b,u),(d,u),(e,u),(g,u),(h,u)]) :
      (P.frame y).ad := (show P.into u (y,u) from
        of_decide_eq_true (List.mem_filter.mp (ent.2.mem_iff.mpr m)).2).2
  have a₁ := get a (by simp)
  have a₂ := get b (by simp)
  have a₃ := get d (by simp)
  have a₄ := get e (by simp)
  have a₅ := get g (by simp)
  have a₆ := get h (by simp)
  obtain ⟨f₁,r₁,_⟩ := run.slope_step surf len p s₂ a₁ a₂
  obtain ⟨f₂,r₂,_⟩ := run.slope_step surf len p s₃ a₂ a₃
  obtain ⟨f₃,r₃,_⟩ := run.slope_step surf len p s₄ a₃ a₄
  obtain ⟨f₄,r₄,_⟩ := run.slope_step surf len p s₅ a₄ a₅
  obtain ⟨f₅,r₅,_⟩ := run.slope_step surf len p s₆ a₅ a₆
  have fixed := ViewPair.aligned_outer
    (ViewPair.aligned_rot (run.aligned surf len s₂ (.inl p.1.1))) (run.outer_now a₁)
  obtain ⟨_,za,au⟩ := edges_of_cyclic surf s₁
  obtain ⟨uh,hz,_⟩ := edges_of_cyclic surf s₇
  rcases fixed with aa|dd
  · have h₀ := f₅.mp (r₄.mp (f₃.mp (r₂.mp (f₁.mp aa))))
    have a₀ := run.force_a aa a₁
    have d₀ := run.force_d h₀ a₆
    exact ⟨a,h,.inl ⟨s₁,s₇⟩,⟨au,a₀⟩,⟨(cut G v).symm za,a₀⟩,⟨(cut G v).symm uh,d₀⟩,hz,d₀⟩
  have h₀ := r₅.mp (f₄.mp (r₃.mp (f₂.mp (r₁.mp dd))))
  have a₀ := run.force_a h₀ a₆
  have d₀ := run.force_d dd a₁
  exact ⟨h,a,.inr ⟨s₇,s₁⟩,⟨(cut G v).symm uh,a₀⟩,⟨hz,a₀⟩,⟨au,d₀⟩,(cut G v).symm za,d₀⟩

theorem StarRun.at_blue (on : run.site fs u) (eq : σ j = p₀) : P.beat σ u := by
  obtain ⟨η,rfl⟩ := (run.h σ).mp eq
  exact on.2.2.2.2 η

theorem StarRun.at_other (on : run.site fs u) (eq : σ j = q₀) : P.start σ u = f C := by
  apply (P.bc_two (P.frame_bc.mp (run.out _ on.1.1).1) σ).resolve_left
  intro h
  have actual := run.at_blue on (σ := fun _ => p₀) rfl
  exact run.ne (((P.at_tag on.1.1 _ _).mp (actual.1.trans h.symm)).trans eq)

end Xinghan.Joint
