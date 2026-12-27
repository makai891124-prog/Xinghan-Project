import ThirteenFanRead

/-! 反向的三格重新对齐到实际到达两行的第七时刻。 -/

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


theorem StarRun.connect_read (lost : P.bothLost)
    (one : run.site fs u) (k : P.constant_neighbor u d D) (adj : run.κ η = τ)
    (h : P.live δ) {π : P.revBits δ} (m : (P.reversePanel h).start π = P.backOne τ) :
    LinkedReading ((P.reversePanel h).history π d 1) (P.history (run.ι η) d 7) := by
  let M := P.reversePanel h
  have a := P.rev_neighbor run.bad h (run.out_d one.1.1 k) k
  have read := run.seven_actual one k adj
  rw [← m] at read
  have hs := M.all_live_of_bad run.bad π
  by_cases r : M.acWay π ((x ∘ mirrorSeat) p) d
  · exact .inl ⟨(M.ac_one hs (a.2 _)).mp r,read.1.mpr r⟩
  have opp := M.meets_s (P.rev_all_cross run.bad lost h)
    (P.finite.2 _ _ k.1).1 (.inl (a.2 _)) r
  exact .inr ⟨M.miss_one hs (a.2 _) opp,read.2.mpr r⟩

theorem StarRun.read_last_three (lost : P.bothLost)
    (one : run.site fs u) (two : run.flip.site fs z)
    (edge : P.onlyEdge σ τ u z) (uz : (cut G v).edge u z)
    (adj : run.κ η = τ) (adj' : run.κ' ξ = σ)
    (l : P.band j p₀ u) (r : P.band j q₀ z)
    (k : P.fixedSix u z y d a w b e) (other : P.fixedSix z u y i₁ i₂ i₃ i₄ e) :
    ThreeInks B (P.history (run.ι η) e 7) (P.history (run.ι η) w 7) (P.history (run.ι η) d 7)
      (P.history (run.ι' ξ) e 7) (P.history (run.ι' ξ) i₃ 7) (P.history (run.ι' ξ) i₁ 7) := by
  have h := P.all_live_of_bad run.bad σ
  obtain ⟨ρ,m⟩ := P.rev_has h h
  obtain ⟨π,n⟩ := P.rev_has h (P.all_live_of_bad run.bad τ)
  let M := P.reversePanel h
  have t := run.rev_pivot lost h one.1.1 l π n ((run.k _).mpr ⟨η,adj⟩)
  have s := run.flip.rev_pivot lost h two.1.1 r ρ m ((run.k' _).mpr ⟨ξ,adj'⟩)
  have old := M.only_reverse (run.rev_only h one two edge m n)
  have rk := P.rev_six run.bad h run.out one.1.1 k
  have ro := P.rev_six run.bad h run.out two.1.1 other
  have actual := M.read_first_three (P.rev_all_cross run.bad lost h) old
    (M.all_live_of_bad run.bad π) (M.all_live_of_bad run.bad ρ) uz rk ro t s
  exact actual.change (run.connect_read lost one k.eD adj h n)
    (run.connect_read lost one k.wD adj h n) (run.connect_read lost one k.dD adj h n)
    (run.flip.connect_read lost two other.eD adj' h m)
    (run.flip.connect_read lost two other.wD adj' h m)
    (run.flip.connect_read lost two other.dD adj' h m)

end Xinghan.Joint
