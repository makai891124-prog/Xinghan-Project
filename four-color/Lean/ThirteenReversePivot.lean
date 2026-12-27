import ThirteenReverseBatch

/-! 每个 D 分支上的全部反向阻挡路径。 -/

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


include run

theorem StarRun.rev_pivot (lost : P.bothLost) (h : P.live δ)
    (on : P.onBit j u) (m : P.band j p₀ u)
    (ρ : P.revBits δ) (paired : (P.reversePanel h).start ρ = P.backOne σ) (flag : σ j = q₀) :
    (P.reversePanel h).pivot ρ u := by
  obtain ⟨d,e,d₀,e₀,split⟩ := run.seven_split on m
  obtain ⟨first,last⟩ := split σ flag
  rw [← paired] at first last
  let M := P.reversePanel h
  have a := P.rev_neighbor run.bad h (run.out_d on d₀) d₀
  have b := P.rev_neighbor run.bad h (run.out_d on e₀) e₀
  have right := M.meets_s (σ := ρ) (P.rev_all_cross run.bad lost h)
    (P.finite.2 _ _ e₀.1).1 (.inl (b.2 ρ)) last
  exact M.force_pivot (M.all_live_of_bad run.bad ρ) a b first right

theorem StarRun.rev_only (h : P.live δ)
    (one : run.site fs u) (two : run.flip.site fs z) (only : P.onlyEdge σ τ u z)
    {ρ π : P.revBits δ} (first : (P.reversePanel h).start ρ = P.backOne σ)
    (last : (P.reversePanel h).start π = P.backOne τ) :
    (P.reversePanel h).onlyEdge ρ π z u := by
  obtain ⟨a,b,d,e,k⟩ := P.back_one_pair only (run.out _ one.1.1).2 (run.out _ two.1.1).2
  unfold Panel.onlyEdge
  rw [first,last]
  exact ⟨b,a,e,d,fun w => (k w).trans or_comm⟩

theorem StarRun.rev_exchange (lost : P.bothLost)
    (one : run.site fs u) (two : run.flip.site fs z)
    (only : P.onlyEdge σ τ u z) (flag : σ j = p₀)
    (a : P.constant_neighbor u d D) (b : P.constant_neighbor z d D)
    (g : P.band j q₀ z) (h : P.live δ)
    {ρ π : P.revBits δ} (first : (P.reversePanel h).start ρ = P.backOne σ)
    (last : (P.reversePanel h).start π = P.backOne τ) :
    (P.reversePanel h).rootSwitch ρ π z u d := by
  let M := P.reversePanel h
  have p := run.flip.rev_pivot lost h two.1.1 g ρ first flag
  have k := run.rev_only h one two only first last
  have c := P.rev_neighbor run.bad h (run.out_d one.1.1 a) a
  have e := P.rev_neighbor run.bad h (run.out_d two.1.1 b) b
  exact M.rootSwitch_rule k (M.all_live_of_bad run.bad ρ) (M.all_live_of_bad run.bad π) p e c

end Xinghan.Joint
