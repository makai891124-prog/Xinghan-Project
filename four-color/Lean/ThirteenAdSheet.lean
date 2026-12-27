import ThirteenAdFar

/-! 同一限制作用于两段真实换色，保留两头的所有非 k 位。 -/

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


structure AdSheet (run : AdRun P Q j p₀ q₀) (k : K G v x l c) where
  wall : P.wallBC j k
  χ : Bits G v x l c' → Bits G v x l c'
  value : Bool
  first : P.fixedRange k value run.ι χ
  last : P.fixedRange k value run.κ χ
  mid : Q.unmovedAD χ

variable {run : AdRun P Q j p₀ q₀} (S : AdSheet run k)


def AdSheet.start (a : V) := P.part (run.ι ∘ S.χ) a

def AdSheet.finish (a : V) := P.lastPart (run.κ ∘ S.χ) a

noncomputable def AdSheet.view (a : V) : ViewPair :=
  ⟨(S.start a).relabel (P.far k a), Q.part S.χ a⟩

theorem AdSheet.link (e : (cut G v).edge a b) : (S.view a).now.link (S.view b).now := by
  have off (u : V) (r : (S.start u).roam) : ¬P.onBit k u :=
    fun t => P.fixed_quiet S.first t (.inl (S.wall.2.2 _ t).1) r
  exact Frame.relabel_flexible (P.part_link (run.ι ∘ S.χ) e)
    (fun s t => P.far_equal e (off _ s) (off _ t))

theorem Frame.bc_prev {s u : Frame} (n : ¬u.ad) (θ : Bool) :
    ((s.tint u).prevC ↔ (u.relabel θ).prevC) ∧
    ((s.tint u).prevNonC ↔ (u.relabel θ).prevNonC) ∧
    ((s.tint u).prevBC ↔ (u.relabel θ).prevBC) ∧
    ((s.tint u).prevAD ↔ (u.relabel θ).prevAD) := by
  simp only [prevNonC,prevBC,prevAD,prevA,prevC,tint,relabel,Frame.ad,bc] at *
  grind only

theorem AdSheet.prev (h : a ∈ l) :
    ((S.finish a).prevC ↔ (S.view a).now.prevC) ∧
    ((S.finish a).prevNonC ↔ (S.view a).now.prevNonC) ∧
    ((S.finish a).prevBC ↔ (S.view a).now.prevBC) ∧
    ((S.finish a).prevAD ↔ (S.view a).now.prevAD) := by
  by_cases on : P.onBit k a
  · let σ : Bits G v x l c := fun _ => S.value
    have val : σ k = S.value := rfl
    have no : ¬(P.part (fun _ : Unit => σ) a).ad :=
      fun t => P.fixed_quiet S.first on (.inl (S.wall.2.2 _ on).1)
        (.inl (by rw [P.fixed_snap S.first on val]; exact t))
    simp only [finish,Panel.lastPart,view,start,P.fixed_snap S.first on val,
      P.fixed_snap S.last on val]
    exact Frame.bc_prev no _
  simp only [finish,Panel.lastPart,view,start,P.fixed_off S.wall.1 run.h S.first on,
    P.fixed_off S.wall.1 run.k S.last on]
  exact run.prev_read (P.far_read S.wall h)

end Xinghan.Joint
