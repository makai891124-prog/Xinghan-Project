import ThirteenAdSync

/-! 把一个分量的方向固定。其他点可单独恢复原有读数，恢复时始终使用整行的真实实现。 -/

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


theorem Panel.fixed_rows (P : Panel G v x l f c) (k : K G v x l c) (γ : Bool) :
    P.rowSet k γ (ReturnOrder.set k γ) := by
  intro σ
  constructor
  · intro h
    refine ⟨σ,?_⟩
    funext a
    by_cases t : a = k
    · subst a
      exact (ReturnOrder.set_at k γ σ).trans h.symm
    exact ReturnOrder.set_off _ _ t
  rintro ⟨σ,rfl⟩
  exact ReturnOrder.set_at _ _ _

def Panel.fixedRange (_ : Panel G v x l f c) (k : K G v x l c) (γ : Bool)
    (ι : Bits G v x l c' → Bits G v x l c) (χ : Bits G v x l c' → Bits G v x l c') :=
  ∀ η, ι η k = γ ↔ ∃ z, χ z = η

variable {ξ : Bits G v x l c' → Bits G v x l c'}

theorem Panel.fixed_at (P : Panel G v x l f c) (h : P.fixedRange k γ ι ξ) (η) :
    ι (ξ η) k = γ := (h _).mpr ⟨η,rfl⟩

theorem Panel.fixed_off (P : Panel G v x l f c) (ne : j ≠ k)
    (h : P.rowSet j p₀ ι) (t : P.fixedRange k γ ι ξ) (off : ¬P.onBit k a) :
    P.part (ι ∘ ξ) a = P.part ι a := by
  have get (r : Ink) :
      (∃ i, P.start ((ι ∘ ξ) i) a = f r) ↔ ∃ η, P.start (ι η) a = f r := by
    refine ⟨fun ⟨i,t⟩ => ⟨ξ i,t⟩,?_⟩
    rintro ⟨η,u⟩
    obtain ⟨w,e⟩ := (h _).mp ((ReturnOrder.set_off γ (ι η) ne).trans (P.row_eq h η))
    obtain ⟨i,m⟩ := (t w).mp (by rw [e,ReturnOrder.set_at])
    refine ⟨i,?_⟩
    rw [Function.comp_apply,m,e,←u]
    cases y : tag (cut G v).edge (lanePin x l) c a with
    | none => simp [start,realize,y,BitFiber.read]
    | some z =>
      have dif : z ≠ k := fun q => off (q ▸ y)
      exact (P.at_tag y _ _).mpr (ReturnOrder.set_off _ _ dif)
  exact Frame.expand ⟨get A,get B,get C,get D,Iff.rfl⟩

theorem Panel.fixed_snap (P : Panel G v x l f c)
    (t : P.fixedRange k γ ι ξ) (on : P.onBit k a) {σ : Bits G v x l c} (val : σ k = γ) :
    P.part (ι ∘ ξ) a = P.part (fun _ : Unit => σ) a := by
  have eq (η) : P.start (ι (ξ η)) a = P.start σ a :=
    (P.at_tag on _ _).mpr ((P.fixed_at t η).trans val.symm)
  simp [part,eq]

theorem Panel.fixed_quiet (P : Panel G v x l f c)
    (t : P.fixedRange k γ ι ξ) (on : P.onBit k a) (bc : (P.frame a).bc) :
    ¬(P.part (ι ∘ ξ) a).roam := by
  let σ : Bits G v x l c := fun _ => γ
  rw [P.fixed_snap t on (show σ k = γ from rfl)]
  have h := P.snap_solo σ (P.bc_no_root bc)
  have g := P.snap_bc σ bc
  exact fun q => q.elim (fun u => h.1.mp u g) h.2.2.1

end Xinghan.Joint
