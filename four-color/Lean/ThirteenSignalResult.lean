import ThirteenSignalTight

/-! 三块反设下只剩 BC 控制位。两个小块隔一轮交替。 -/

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

open Fifteen
variable {η ρ : Bits G v x l c'} {s t : Prop}

theorem StarRun.next_Q (t : StarRun P Q R j p₀ q₀) (η : Bits G v x l c') :
    ∃ ζ, t.ι' ζ = t.κ η ∧ P.send (Q.half η) = R.start ζ := by
  obtain ⟨ζ,h⟩ := (t.h' (t.κ η)).mp (P.row_eq t.k η)
  refine ⟨ζ,h,?_⟩
  rw [show Q.half η = P.start (t.κ η) from t.go.2.1 η,← h]
  exact t.go'.1 ζ

theorem StarRun.next_R (t : StarRun P Q R j p₀ q₀) (ζ : Bits G v x l c'') :
    ∃ η, t.ι η = t.κ' ζ ∧ P.send (R.half ζ) = Q.start η := by
  obtain ⟨η,h⟩ := (t.h (t.κ' ζ)).mp (P.row_eq t.k' ζ)
  refine ⟨η,h,?_⟩
  rw [show R.half ζ = P.start (t.κ' ζ) from t.go'.2.1 ζ,← h]
  exact t.go.1 η

def Panel.onlyBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.tenFork Q R ∧ P.fourClock ∧
  (∀ η, P.send (Q.half η) ∈ R.space) ∧ (∀ ζ, P.send (R.half ζ) ∈ Q.space) ∧
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧ P.outBC j ∧ P.allFlip j ∧ b ≠ d ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    P.oppositeContacts Q R j b d ∧ (P.star j fs).length % 2 = 0 ∧
    12 ≤ (P.star j fs).length ∧
    (ConnectedLinks (cut G v).edge fs → 14 ≤ (P.star j fs).length) ∧
    ∃ run : StarRun P Q R j b d, run.measure fs

theorem Trio.control_BC (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.starFork Q R fs) : P.onlyBC Q R fs := by
  have clock := h.clock_of_star bad surf fill t
  obtain ⟨fork,a,j,b,d,m,on,ret,spec,ad|⟨out,ne,cx,run,y⟩⟩ := t
  · obtain ⟨_,_,pass,again,_⟩ := fork.1
    obtain ⟨⟨g⟩,_⟩ := P.ad_legs Q R bad h.ab h.ac pass again (P.ad_sign on ad.1 ad.2) spec
    exact (g.impossible surf fill).elim
  refine ⟨fork,clock,?_,?_,a,j,b,d,m,on,ret,out,P.flip_of_bc ret (out _ on).1,ne,spec,cx,
    P.star_even out surf,y.2.1,?_,run,y⟩
  · intro η
    obtain ⟨ζ,_,e⟩ := run.next_Q η
    rw [e]
    exact R.start_mem ζ
  · intro ζ
    obtain ⟨η,_,e⟩ := run.next_R ζ
    rw [e]
    exact Q.start_mem η
  exact run.fourteen (h.allCross bad (surface_rim surf) fork)
    (h.both_lost bad (surface_rim surf) fork) surf

theorem Trio.three_BC (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    P.onlyBC Q R fs ∨ Q.onlyBC R P fs ∨ R.onlyBC P Q fs := by
  rcases h.three_stars bad surf with t|t|t
  · exact .inl (h.control_BC bad surf fill t)
  · exact .inr (.inl (h.rot.control_BC bad surf fill t))
  exact .inr (.inr (h.rot.rot.control_BC bad surf fill t))

end Xinghan.Joint
