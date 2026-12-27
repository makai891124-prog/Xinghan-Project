import ThirteenFibreLeads

/-! 两侧小块的来回关系投到最短表后仍然遍及每一行。五步终点唯一，因而大块的身份保持。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


variable {s₁ : List V} {b₀ d₀ d₂ : V → Color}

variable {σ₁ τ₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {η₁ : Bits (reduced G v fs) v x s₁ (seenColor fs b₀ c')}
variable {j₁ : K (reduced G v fs) v x s₁ (seenColor fs b₀ c)}
variable {q : Surgery.minimum (cut G v) x fs} {r : roster fs s₁}

theorem Trio.focus_pass (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (q : Surgery.minimum (cut G v) x fs) (r : roster fs s₁) (b₀ : V → Color)
    (t : P.throughAll Q) : (P.focused q r b₀).throughAll (Q.focused q r b₀) := by
  intro η₁
  obtain ⟨η,m⟩ := h.rot.row_onto bad q r η₁
  obtain ⟨⟨σ,n⟩,⟨τ,y⟩⟩ := t η
  obtain ⟨σ₁,g⟩ := P.focus_row q r b₀ σ
  obtain ⟨τ₁,l⟩ := P.focus_row q r b₀ τ
  refine ⟨⟨σ₁,?_⟩,⟨τ₁,?_⟩⟩
  · rw [←Panel.focus_half_eq (P := P) (q := q) (r := r) bad g,n]
    exact Panel.focus_start_eq (P := Q) (q := q) (r := r) m
  rw [←Panel.focus_half_eq (P := Q) (q := q) (r := r) bad m,y]
  exact Panel.focus_start_eq (P := P) (q := q) (r := r) l

theorem Panel.pass_unique (a : P.throughAll R) (b : Q.throughAll R) :
    mask c = mask c' := by
  obtain ⟨σ,e⟩ := (a fun _ => false).2
  obtain ⟨τ,g⟩ := (b fun _ => false).2
  exact (P.space_spec.mp (P.start_mem σ)).2.symm.trans
    ((congrArg mask (e.symm.trans g)).trans (Q.space_spec.mp (Q.start_mem τ)).2)

theorem Panel.discBC.ext (t : P.discBC Q R fs) : P.extendedBC Q R fs :=
  t.1.1.1.1.1.1.1.1.1.1

end Xinghan.Joint
