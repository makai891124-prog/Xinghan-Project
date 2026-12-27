import ThirteenOrderNetwork

/-! 任意长度的两列共首尾外邻点等长，四种读数按物理位置配对。 -/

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


open Crossing
variable {S : List (V → Color)}

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

def Panel.sameSite (P : Panel G v x l f c) (σ : Bits G v x l c) (u z a b : V) :=
  (P.outerSpoke σ u A a ∧ P.outerSpoke σ z A b ∧
    Walk (cut G v).edge (P.offEdge σ u z B A) a b ∧
    Walk (joinedGraph G v x).edge (P.offEdge σ u z A C) a b) ∨
  (P.outerSpoke σ u D a ∧ P.outerSpoke σ z D b ∧
    Walk (cut G v).edge (P.offEdge σ z u C D) a b ∧
    Walk (cut G v).edge (P.offEdge σ u z B D) a b)

theorem Panel.align_strips (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (left : Strip (cut G v) (P.mark σ u) i₀ a L₀ b)
    (right : Strip (cut G v) (P.mark σ z) i₀ a R₀ b) :
    L₀.length = R₀.length ∧ Parallel (P.sameSite σ u z) (a :: L₀) (a :: R₀) := by
  have w := (P.outer_bands t e k false).synchronize (P.outer_bands t e k true)
    (left.tie_in _ _) (right.tie_in _ _)
  obtain ⟨l,r,d'⟩ := P.away_layer σ u z
  refine ⟨Nat.succ.inj w.length,w.map ?_⟩
  rintro i j ⟨s',mi,mj,h,g⟩
  cases s'
  · exact .inl ⟨mi,mj,tie_back h (.inr l),g⟩
  exact .inr ⟨mi,mj,tie_back h (.inl r),tie_back g (.inl d')⟩

theorem Panel.site_exterior (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z) (p₀ : P.splitEnds σ u z d w)
    (h : P.sameSite σ u z a b) (a₀ : P.start σ a = f A) :
    (a = d ∧ b = w) ∨ Walk (cut G v).edge (P.offEdge σ u z A C) a b := by
  rcases h with ⟨m,n,_,j⟩|⟨m,_⟩
  · by_cases r : Walk (cut G v).edge (P.offEdge σ u z A C) a b
    · exact .inr r
    exact .inl (P.split_one t e k p₀ ⟨m,n,j,r⟩)
  exact nomatch P.chart.separate (m.2.symm.trans a₀)

end Xinghan.Joint
