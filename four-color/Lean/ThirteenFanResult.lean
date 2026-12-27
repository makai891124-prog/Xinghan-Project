import ThirteenFanEven

/-! 取等与紧邻的奇数均已排除。保留分支的真实控制位和行映射。 -/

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


include run in
theorem StarRun.fourteen (all : P.allCross) (lost : P.bothLost)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    14 ≤ (P.star j fs).length := by
  have bound := run.at_least surf
  have neq := run.not_twelve all lost surf links
  have even := P.star_even run.out surf
  omega

include run in
theorem StarRun.fourteen_half {S : List (V → Color)}
    (full : Full (cut G v).edge (lanePin x l) c S)
    (big : 2 * P.space.length = S.length)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    14 ≤ (P.star j fs).length := by
  have rim := surface_rim surf
  have all : P.allCross := fun σ b d ne _ mem ac =>
    P.large_pinned run.bad rim full big (P.start_mem σ) b d ne mem ac
  exact run.fourteen all (P.both_lost run.bad rim full big) surf links

def Panel.fourteenFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.tenFork Q R ∧
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    (((P.frame a).ad ∧ (b = d ↔ P.rSide a)) ∨
     (P.outBC j ∧ b ≠ d ∧ P.oppositeContacts Q R j b d ∧
      (P.star j fs).length % 2 = 0 ∧ 14 ≤ (P.star j fs).length ∧
      ∃ run : StarRun P Q R j b d, run.measure fs))

theorem Trio.fourteen_control (h : Trio P Q R)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (k : P.starFork Q R fs) : P.fourteenFork Q R fs := by
  obtain ⟨fork,a,j,b,d,m,on,ret,spec,ad|⟨out,ne,cx,run,w⟩⟩ := k
  · exact ⟨fork,a,j,b,d,m,on,ret,spec,.inl ad⟩
  have all := h.allCross run.bad (surface_rim surf) fork
  have lost := h.both_lost run.bad (surface_rim surf) fork
  exact ⟨fork,a,j,b,d,m,on,ret,spec,.inr ⟨out,ne,cx,P.star_even out surf,
    run.fourteen all lost surf links,run,w⟩⟩

theorem Trio.three_fourteen (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    P.fourteenFork Q R fs ∨ Q.fourteenFork R P fs ∨ R.fourteenFork P Q fs := by
  rcases h.three_stars bad surf with k|k|k
  · exact .inl (h.fourteen_control surf links k)
  · exact .inr (.inl (h.rot.fourteen_control surf links k))
  exact .inr (.inr (h.rot.rot.fourteen_control surf links k))

def Panel.shortControls (P : Panel G v x l f c) (fs : List (Face V)) :=
  ∀ j a, a ∈ l → P.onBit j a → P.returnsAt j a →
    (P.frame a).bc ∧ (P.star j fs).length < 14

theorem Panel.no_short_controls (h : P.fourteenFork Q R fs)
    (check : P.shortControls fs) : False := by
  obtain ⟨_,a,j,b,d,m,on,ret,_,k⟩ := h
  obtain ⟨bc,len⟩ := check j a m on ret
  rcases k with ad|⟨_,_,_,_,bound,_⟩
  · exact (P.frame_good a).mp ad.1 bc
  omega

theorem Trio.short_double (h : Trio P Q R) (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (a : P.shortControls fs) (b : Q.shortControls fs) (d : R.shortControls fs) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  rcases h.three_fourteen bad surf links with k|k|k
  · exact Panel.no_short_controls k a
  · exact Panel.no_short_controls k b
  exact Panel.no_short_controls k d

end Xinghan.Joint
