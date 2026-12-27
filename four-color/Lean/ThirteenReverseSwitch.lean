import ThirteenReverseFlags

/-! 控制边两侧，A 与 D 都必须换根。 -/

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

variable (run : StarRun P Q R j p₀ q₀)
variable {δ : Bits G v x l c} {η : Bits G v x l c'}


def StarRun.pairedRoots (fs : List (Face V)) (u z a d : V) :=
  P.commonAD fs u z a d ∧
  ∀ σ, σ j = p₀ →
    let τ := toggleAt j σ
    P.onlyEdge σ τ u z ∧ P.pivot σ u ∧ P.pivot τ z ∧
    P.rootSwitch σ τ u z a ∧ P.priorSwap σ τ u z d ∧ run.sevenAcross σ τ u z d ∧
    (∀ y, P.constant_neighbor u y A → P.constant_neighbor z y A → P.rootSwitch σ τ u z y) ∧
    (∀ y, P.constant_neighbor u y D → P.constant_neighbor z y D →
      P.priorSwap σ τ u z y ∧ run.sevenAcross σ τ u z y)

theorem StarRun.paired_roots (trio : Trio P Q R) (fork : P.tenFork Q R)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (len : (P.star j fs).length = 12) :
    ∃ u z a d, run.complete_arm fs u z ∧ run.flip.complete_arm fs z u ∧
      P.forcedPair j p₀ q₀ fs u z ∧ run.pairedRoots fs u z a d := by
  obtain ⟨u,z,k,m,whole⟩ := run.forced_pair trio fork surf links len
  have lost := trio.both_lost run.bad (surface_rim surf) fork
  have keep := whole
  obtain ⟨_,_,_,l,r,a,d,common,act⟩ := keep
  refine ⟨u,z,a,d,k,m,whole,common,?_⟩
  intro σ flag
  have other := flip_label run.ne flag
  obtain ⟨_,_,_,_,first⟩ := l.2
  obtain ⟨_,_,_,_,last⟩ := r.2
  obtain ⟨edge,a₀,all⟩ := act σ flag
  have rev (y) (e : P.constant_neighbor u y D) (g : P.constant_neighbor z y D) :=
    run.prior_swap lost k.1 m.1 edge flag other e g r.1 l.1
  have reversed (y) (e : P.constant_neighbor u y D) (g : P.constant_neighbor z y D) :
      P.priorSwap σ (toggleAt j σ) u z y ∧ run.sevenAcross σ (toggleAt j σ) u z y :=
    ⟨rev y e g,run.seven_exchange k.1 m.1 flag other e g (rev y e g)⟩
  have opp := reversed d common.2.2.2.1 common.2.2.2.2
  exact ⟨edge,(first _ flag).2.2.1,(last _ other).2.2.1,a₀,opp.1,opp.2,all,reversed⟩

end Xinghan.Joint
