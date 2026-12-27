import ThirteenAdHalves

/-! 只要外侧边的一端在 Q 中也是外侧自由 BC 点，两头的同一 P 位就完全同步。 -/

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

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.injections : Function.Injective run.ι ∧ Function.Injective run.κ := by
  constructor
  · intro a b e
    exact encoding_inj _ _ _ ((run.go.1 a).symm.trans
      ((congrArg P.half e).trans (run.go.1 b)))
  intro a b e
  exact Q.half_inj run.bad ((run.go.2.1 a).trans
    ((congrArg P.start e).trans (run.go.2.1 b).symm))

def AdRun.synced (k : K G v x l c) (m : K G v x l c') (β γ : Bool) : Prop :=
  ∀ η, (η m = β ↔ run.ι η k = γ) ∧ (η m = β ↔ run.κ η k = γ)

theorem AdRun.sync_rows (ne : j ≠ k) (la : P.onBit k a) (r : Q.onBit m a)
    {u w : Color} {η₀ : Bits G v x l c'} (h : Q.start η₀ a = u)
    (s : ∀ η, Q.start η a = u → P.start (run.ι η) a = w ∧ P.start (run.κ η) a = w) :
    run.synced k m (η₀ m) (run.ι η₀ k) := by
  have eq := (s η₀ h).1
  have e (η : Bits G v x l c') (t : η m = η₀ m) :=
    s η (((Q.at_tag r _ _).mpr t).trans h)
  have a₀ := P.bit_iff run.injections.1 run.h ne
    (fun η t => (P.at_tag la _ _).mp ((e η t).1.trans eq.symm))
  have a₁ := P.bit_iff run.injections.2 run.k ne
    (fun η t => (P.at_tag la _ _).mp ((e η t).2.trans eq.symm))
  exact fun η => ⟨a₀ η,a₁ η⟩

theorem AdRun.sync_gate (ne : j ≠ k) (la : P.onBit k a) (g : (Q.frame a).gateBC)
    (t : run.latch a) :
    ∃ m β γ, Q.outBC m ∧ run.synced k m β γ := by
  obtain ⟨m,r⟩ := Q.mobile_tag g.1
  have out := Q.out_of_one r (.inl g.1.1) g.2
  rcases t with h|h
  · obtain ⟨η,e⟩ := g.1.2
    exact ⟨m,_,_,out,run.sync_rows ne la r e h⟩
  obtain ⟨η,e⟩ := g.1.1
  exact ⟨m,_,_,out,run.sync_rows ne la r e h⟩

end Xinghan.Joint
