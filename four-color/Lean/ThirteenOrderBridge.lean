import ThirteenOrderRelabel

/-! 一处首帧或反向首帧同读，在另一端同样出现，颜色互补。 -/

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

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

theorem Panel.transfer_read (P : Panel G v x l f c) (e : P.onlyEdge σ τ u z)
    (hs : P.live σ) (ht : P.live τ)
    (pair : P.sameSite σ u z a b) (start : P.start σ a = f A)
    (hit : P.history σ a 1 = P.history σ z 1) :
    P.history τ b 1 = P.history τ u 1 ∧
    ((P.history σ a 1 = A ∧ P.history τ b 1 = D) ∨
      (P.history σ a 1 = D ∧ P.history τ b 1 = A)) := by
  rcases pair with ⟨m,n,_,p⟩|⟨m,_⟩
  · exact (P.split_reads e hs ht (P.split_of_unlike e ((P.unlike_read e hs m).mpr hit) n p)).2
  exact nomatch P.chart.separate (m.2.symm.trans start)

theorem StarRun.Sole.transfer_back (h : run.Sole u z)
    (rim : RimLaw (cut G v).edge x) (hs : P.live δ) {ρ π : P.revBits δ}
    (m : (P.reversePanel hs).start ρ = P.backOne (run.κ η))
    (n : (P.reversePanel hs).start π = P.backOne (run.κ' ξ))
    (e : (P.reversePanel hs).onlyEdge ρ π u z)
    (pair : (P.reversePanel hs).sameSite ρ u z a b)
    (c₀ : P.constant_neighbor u a D) (d₀ : P.constant_neighbor z b D)
    (hit : P.history (run.ι η) a 7 = P.history (run.ι η) z 7) :
    P.history (run.ι' ξ) b 7 = P.history (run.ι' ξ) u 7 ∧
    ((P.history (run.ι η) a 7 = A ∧ P.history (run.ι' ξ) b 7 = B) ∨
     (P.history (run.ι η) a 7 = B ∧ P.history (run.ι' ξ) b 7 = A)) := by
  let M := P.reversePanel hs
  have wa := (h.seven_reverse rim hs m c₀).mpr hit
  have live := M.all_live_of_bad run.bad
  have aa := (M.unlike_read e (live ρ) wa.1).mp wa
  obtain ⟨w,k⟩ := M.transfer_read e (live ρ) (live π) pair wa.1.2 aa
  have start : M.outerSpoke π z A b :=
    ⟨(cut G v).symm d₀.1,(P.rev_neighbor run.bad hs (run.flip.out_d h.right.1 d₀) d₀).2 π⟩
  have bb := (M.unlike_read (M.only_reverse e) (live π) start).mpr w
  have y := (h.swap.seven_reverse rim hs n d₀).mp bb
  refine ⟨y,?_⟩
  have f₁ := M.ac_one (live ρ) wa.1.2
  have f₂ := M.ac_one (live π) start.2
  rw [P.prior_reverse hs m] at f₁
  rw [P.prior_reverse hs n] at f₂
  have a₇ := run.seven_root h.left.1 c₀ (η := η)
    (by rw [run.seven_two]; exact h.seven_off rim η ((cut G v).symm c₀.1))
  have b₇ := run.flip.seven_root h.right.1 d₀ (η := ξ)
    (by rw [run.flip.seven_two]; exact h.swap.seven_off rim ξ ((cut G v).symm d₀.1))
  change (_ ↔ P.priorWay (run.κ η) a) ∧ (_ ↔ ¬P.priorWay (run.κ η) a) at a₇
  change (P.history (run.ι' ξ) b 7 = A ↔ P.priorWay (run.κ' ξ) b) ∧
    (P.history (run.ι' ξ) b 7 = B ↔ ¬P.priorWay (run.κ' ξ) b) at b₇
  grind only

end Xinghan.Joint
