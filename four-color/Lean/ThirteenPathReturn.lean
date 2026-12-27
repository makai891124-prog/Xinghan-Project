import ThirteenPathBadge

/-! 两处内侧过渡不可能同时落在 r 侧以外的 AD 控制分量上。 -/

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

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

theorem AdLine.outside_same (line : AdLine run k m) (ne : p₀ ≠ q₀)
    (fill : TriangleSpan (cut G v).edge) (η : Bits G v x l c')
    (hd : P.onBit j d) (hw : P.onBit j w) (q : Walk (cut G v).edge (Q.onBit m) d w) :
    run.parityAt η d ↔ run.parityAt η w := by
  have t := P.tag_walk hd hw
  have r := Panel.walk_change (T := fun z => (P.frame z).ad) t
    (fun z on => (run.relation _ on).1)
  rw [← run.badge_at η hd,← run.badge_at η hw]
  exact fill.transfer r q (run.badge η) (fun _ _ h k e =>
    ⟨line.badge_step ne η h k e,line.badge_step ne η k h e.rev⟩)

variable (run : AdRun P Q j p₀ q₀)

include run

theorem AdRun.fixed_return (surf : Surface (cut G v).edge x fs)
    (fill : TriangleSpan (cut G v).edge) : p₀ = q₀ := by
  obtain ⟨k,wall⟩ := run.wall fill surf
  obtain ⟨m,β,γ,out,anti,_,a,b,d,u,z,w,h,r,t,s,_,_,walk,_⟩ := run.paired_gaps wall surf
  have F := run.to_line wall out anti
  apply byContradiction
  intro ne
  let η : Bits G v x l c' := fun _ => false
  have eq := F.outside_same ne fill η (run.outer_j wall surf h ne)
    (run.outer_j wall surf t ne) walk
  exact iff_not_self (eq.symm.trans (run.opposite_readings wall surf h t (by omega) η))

theorem AdRun.must_inside (surf : Surface (cut G v).edge x fs)
    (fill : TriangleSpan (cut G v).edge) (on : P.onBit j a) : P.rSide a :=
  (run.relation _ on).2.mp (run.fixed_return surf fill)
end Xinghan.Joint
