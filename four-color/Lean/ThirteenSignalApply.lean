import ThirteenSignalFlat

/-! 不限制分组图总数。若出现三支箭头 P → Q → P → Q，五圈就能双重复用。 -/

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

theorem Shuttle.not_blocked (W : Shuttle P Q) (rim : RimLaw (cut G v).edge x) :
    ¬W.blocked := by
  intro ok
  have a := rim W.weight (fun _ _ => Log.reverse_index _ _)
    (fun _ _ _ e u w => Log.flat (W.triangle ok e u w))
  have b := W.rim_weight ok
  omega

theorem Shuttle.double (W : Shuttle P Q) (rim : RimLaw (cut G v).edge x) : DoubleUse G v := by
  apply byContradiction
  intro bad
  exact W.not_blocked rim ⟨(P.all_live_of_bad bad W.first).1,(Q.all_live_of_bad bad W.second).1,
    (P.all_live_of_bad bad W.third).1⟩

theorem Panel.no_shuttle (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬DoubleUse G v) (surf : Surface (cut G v).edge x fs) :
    ¬Nonempty (Shuttle P Q) :=
  fun ⟨W⟩ => bad (W.double (surface_rim surf))

theorem AdRun.no_same (run : AdRun P Q j p₀ q₀)
    (rim : RimLaw (cut G v).edge x) : p₀ ≠ q₀ := by
  intro eq
  let η : Bits G v x l c' := fun _ => false
  obtain ⟨ρ,_,s⟩ := run.further eq η
  have W : Shuttle P Q := ⟨run.ι η,η,run.κ η,ρ,run.go.1 η,run.go.2.1 η,s⟩
  exact run.bad (W.double rim)

theorem AdRun.impossible (run : AdRun P Q j p₀ q₀) (surf : Surface (cut G v).edge x fs)
    (fill : TriangleSpan (cut G v).edge) : False :=
  run.no_same (surface_rim surf) (run.fixed_return surf fill)

end Xinghan.Joint
