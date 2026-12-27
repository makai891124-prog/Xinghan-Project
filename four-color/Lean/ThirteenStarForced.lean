import ThirteenStarFunnel

/-! 同一单边的两份相反起点。先固定点，再任取初始值与路径支集。 -/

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


def Panel.fixedPivot (P : Panel G v x l f c) (j : K G v x l c) (p₀ : Bool) (u : V) :=
  P.band j p₀ u ∧
  ∃ a b, P.constant_neighbor u a A ∧ P.constant_neighbor u b A ∧
    ∀ σ, σ j = p₀ → P.acWay σ (x p) a ∧ P.acWay σ (x s) b ∧ P.pivot σ u ∧ P.beat σ u

variable (run : StarRun P Q R j p₀ q₀)

theorem StarRun.fix_pivot (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (len : (P.star j fs).length = 12) (k : run.complete_arm fs u z)
    (all : P.allCross) : P.fixedPivot j p₀ u := by
  have r := run.band surf links len k
  obtain ⟨a,b,ea,eb,h⟩ := P.pivot_group run.bad all r
  refine ⟨r,a,b,ea,eb,?_⟩
  intro σ flag
  obtain ⟨l,r,o⟩ := h σ flag
  exact ⟨l,r,o,run.at_blue k.1 flag⟩

theorem flip_label (n : p₀ ≠ q₀) (eq : σ j = p₀) :
    toggleAt j σ j = q₀ := by
  rw [toggleAt,ReturnOrder.set_at,eq]
  cases p₀ <;> cases q₀ <;> simp_all

theorem StarRun.exchange (one : run.site fs u) (two : run.flip.site fs z)
    (all : ∀ y, P.onBit j y ↔ y = u ∨ y = z) (eq : σ j = p₀) :
    P.onlyEdge σ (toggleAt j σ) u z := by
  have other := flip_label run.ne eq
  exact ⟨(run.at_blue one eq).1,run.flip.at_other two eq,run.at_other one other,
    (run.flip.at_blue two other).1,fun w => (P.flip_at_tag σ j w).trans (all w)⟩

def Panel.forcedPair (P : Panel G v x l f c) (j : K G v x l c)
    (p₀ q₀ : Bool) (fs : List (Face V)) (u z : V) :=
  u ≠ z ∧ (cut G v).edge u z ∧ (∀ y, P.onBit j y ↔ y = u ∨ y = z) ∧
  P.fixedPivot j p₀ u ∧ P.fixedPivot j q₀ z ∧
  ∃ a d, P.commonAD fs u z a d ∧
    ∀ σ, σ j = p₀ →
      P.onlyEdge σ (toggleAt j σ) u z ∧
      P.rootSwitch σ (toggleAt j σ) u z a ∧
      ∀ y, P.constant_neighbor u y A → P.constant_neighbor z y A →
        P.rootSwitch σ (toggleAt j σ) u z y

theorem StarRun.forced_pair (trio : Trio P Q R) (fork : P.tenFork Q R)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (len : (P.star j fs).length = 12) :
    ∃ u z, run.complete_arm fs u z ∧ run.flip.complete_arm fs z u ∧
      P.forcedPair j p₀ q₀ fs u z := by
  have all := trio.allCross run.bad (surface_rim surf) fork
  obtain ⟨u,z,ne,uz,both,k,m⟩ := run.two_fans surf links len
  obtain ⟨a,d,joint⟩ := run.common surf len k
  have p := run.fix_pivot surf links len k all
  refine ⟨u,z,k,m,ne,uz,both,p,run.flip.fix_pivot surf links len m all,a,d,joint,?_⟩
  intro σ eq
  obtain ⟨_,_,_,_,ways⟩ := p.2
  have cut := (ways σ eq).2.2.1
  have pair := run.exchange k.1 m.1 both eq
  have step := P.rootSwitch_rule pair (P.all_live_of_bad run.bad σ)
    (P.all_live_of_bad run.bad _) cut (a := a)
  exact ⟨pair,step joint.2.1 joint.2.2.1,fun _ => P.rootSwitch_rule pair
    (P.all_live_of_bad run.bad σ) (P.all_live_of_bad run.bad _) cut⟩

end Xinghan.Joint
