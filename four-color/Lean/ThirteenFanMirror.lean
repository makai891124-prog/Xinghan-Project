import ThirteenFanOpposed

/-! 反读后六点顺序也反转，公共 D 点作新起点。 -/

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


theorem Panel.rev_frame (P : Panel G v x l f c) (h : P.live δ) (i : V) :
    ((P.reversePanel h).frame i).ad ↔ (P.frame i).ad := by
  rw [(P.reversePanel h).frame_ad,P.frame_ad,P.back_one_mask]
  change (mask c i ≠ (f C).1) ↔ _
  rw [P.pair]

theorem Panel.touches_out (P : Panel G v x l f c) (out : P.outBC j)
    (on : P.onBit j u) (edge : (cut G v).edge a u) : ¬ P.rSide a := by
  have good : P.passable u := .inr (by
    unfold Panel.onBit at on
    rw [on]
    simp)
  exact fun h => (out _ on).2 (Walk.step h (.inl edge) good)

theorem Panel.rev_a (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.live δ) (outside : ¬ P.rSide a) (e : P.constant_neighbor u a A) :
    (P.reversePanel h).constant_neighbor u a D := by
  refine ⟨e.1,?_⟩
  intro ρ
  obtain ⟨τ,eq⟩ := P.rev_from bad h ρ
  exact (congrFun eq a).trans ((P.back_one_out τ outside).trans (e.2 τ))

theorem Panel.rev_six (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.live δ) (out : P.outBC j) (on : P.onBit j u)
    (k : P.fixedSix u z y d a w b e) :
    (P.reversePanel h).fixedSix u z e b w a d y := by
  have revD {o} (r : P.constant_neighbor u o D) :=
    P.rev_neighbor bad h (P.touches_out out on r.1) r
  have revA {o} (r : P.constant_neighbor u o A) :=
    P.rev_a bad h (P.touches_out out on r.1) r
  refine ⟨k.rim.rev (fun h => (cut G v).symm h),revD k.eD,revA k.bA,revD k.wD,
    revA k.aA,revD k.dD,revA k.yA,?_⟩
  intro i iu ad
  exact (List.mem_reverse).mpr (k.cover i iu ((P.rev_frame h i).mp ad))

variable (run : StarRun P Q R j p₀ q₀)

def Panel.beforeOpposed (P : Panel G v x l f c) (σ : Bits G v x l c) (d w : V) :=
  let path := Link (cut G v).edge (P.backOne σ) (f D) (f B)
  (path (x t) d ∧ path (x q) w) ∨ (path (x q) d ∧ path (x t) w)

theorem StarRun.other_two_back (lost : P.bothLost) (one : run.site fs u)
    (two : run.flip.site fs z) (edge : P.onlyEdge σ τ u z) (flag : τ j = q₀)
    (band : P.band j p₀ u) (k : P.fixedSix u z y d a w b e) :
    P.beforeOpposed τ d w := by
  have h := P.all_live_of_bad run.bad σ
  obtain ⟨ρ,m⟩ := P.rev_has h h
  obtain ⟨π,n⟩ := P.rev_has h (P.all_live_of_bad run.bad τ)
  let M := P.reversePanel h
  have p := run.rev_pivot lost h one.1.1 band π n flag
  have old := run.rev_only h one two edge m n
  have rev := P.rev_six run.bad h run.out one.1.1 k
  have actual := M.other_two (P.rev_all_cross run.bad lost h)
    (M.all_live_of_bad run.bad π) (M.all_live_of_bad run.bad ρ) (M.only_reverse old) rev p
  simp only [Panel.beforeOpposed,← n]
  rcases actual with ⟨l,r⟩|⟨l,r⟩
  · exact .inr ⟨r,l⟩
  exact .inl ⟨r,l⟩

end Xinghan.Joint
