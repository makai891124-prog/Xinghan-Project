import ThirteenPathSide

/-! 将交集中的相对符号延伸到相邻的自由 BC 点。 -/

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

def AdRun.badge (run : AdRun P Q j p₀ q₀) (η : Bits G v x l c') (a : V) :=
  (P.onBit j a ∧ run.parityAt η a) ∨ ((P.frame a).gateBC ∧ Q.start η a = f C)

theorem AdRun.badge_at (run : AdRun P Q j p₀ q₀) (η : Bits G v x l c')
    (h : P.onBit j a) : run.badge η a ↔ run.parityAt η a := by
  have n (g : (P.frame a).gateBC) : False :=
    (P.frame_good a).mp (run.relation _ h).1 (.inl g.1.1)
  exact ⟨fun y => (y.resolve_right (fun z => n z.1)).2,fun y => .inl ⟨h,y⟩⟩

include line

theorem AdLine.at_exit (η : Bits G v x l c') (h : Q.mStep m a b)
    (bc : (P.frame a).mobileBC) :
    run.parityAt η b ↔ Q.start η a = f C := by
  have v := (P.snap_read _ _).2.2.2.mp (line.force_D h bc.1 η)
  have u := Q.bc_two (Q.frame_bc.mp (line.out _ h.1).1) η
  have w := Q.bc_two (Q.frame_bc.mp (line.out _ h.2.1).1) η
  have n := (Q.space_spec.mp (Q.start_mem η)).1.1 _ _ h.2.2.1
  have z : f A ≠ f D := fun e => nomatch P.chart.separate e
  unfold AdRun.parityAt
  grind only

theorem AdLine.badge_step (ne : p₀ ≠ q₀) (η : Bits G v x l c')
    (ka : Q.onBit m a) (kb : Q.onBit m b)
    (e : SupportedStep (cut G v) (fun u => (P.frame u).ad) a b) :
    run.badge η a → run.badge η b := by
  have step (no : ¬((P.frame a).ad ∧ (P.frame b).ad)) : Q.mStep m a b :=
    ⟨ka,kb,e.1,e.2.resolve_left no⟩
  rintro (⟨h,y⟩|⟨g,z⟩)
  · have r := (run.relation _ h).1
    by_cases t : (P.frame b).ad
    · exact .inl ⟨run.next_inside h t e.1,
        (run.parity_edge η e.1 r t (line.out _ ka).1 (line.out _ kb).1).mp y⟩
    have bc := P.next_mobile line.wall h
      (byContradiction fun u => t ((P.frame_good b).mpr u)) ((cut G v).symm e.1)
    have out : ¬P.rSide b := fun u => ne ((run.relation _ h).2.mpr
      (((P.frame_link e.1).2.2 (.inl r) (.inr bc)).mpr u))
    have us := Q.m_step_symm (step (fun s => t s.2))
    exact .inr ⟨⟨bc,out⟩,(line.at_exit η us bc).mp y⟩
  have us := step (fun s => (P.frame_good a).mp s.1 (.inl g.1.1))
  have inside := line.mobile_inside us g.1
  have root : ¬P.rSide b := fun u =>
    g.2 (((P.frame_link e.1).2.2 (.inr g.1) (.inl (run.inward_ad inside))).mpr u)
  exact .inl ⟨(inside.resolve_right (fun x => root x.2)).1,(line.at_exit η us g.1).mpr z⟩
end Xinghan.Joint
