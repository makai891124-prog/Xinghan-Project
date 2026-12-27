import ThirteenAdSheet

/-! 两段批量读数的逐项匹配。 -/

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


theorem Panel.batch_mix (P : Panel G v x l f c) [Nonempty α]
    (φ : α → Bits G v x l c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    Frame.mixed (P.part φ a) (P.part φ b) (P.part φ d) :=
  (P.slice_route P φ ab bd da).1.2.2.2

variable {run : AdRun P Q j p₀ q₀} (S : AdSheet run k)


theorem AdSheet.go :
    P.batch Q (run.ι ∘ S.χ) S.χ ∧ Q.batch P S.χ (run.κ ∘ S.χ) :=
  ⟨fun i => run.go.1 (S.χ i),fun i => run.go.2.1 (S.χ i)⟩

theorem AdSheet.back_leg (ab : (cut G v).edge a b)
    (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (S.view a).swap.leg (S.view b).swap (S.view d).swap := by
  have ma := Q.batch_disjoint (Q := P) run.bad S.go.2 (P.finite.2 _ _ ab).1
  have ea := Q.batch_exclude (Q := P) run.bad S.go.2 ab
  have eb := Q.batch_exclude (Q := P) run.bad S.go.2 ((cut G v).symm ab)
  have tw := Q.batch_witness (Q := P) run.bad S.go.2 ab bd da
  obtain ⟨i,j,k,n⟩ := S.prev (P.finite.2 _ _ ab).1
  obtain ⟨o,_,t,w⟩ := S.prev (P.finite.2 _ _ bd).1
  obtain ⟨u,m,_⟩ := S.prev (P.finite.2 _ _ da).1
  unfold finish at i j k n o t w u m
  simp only [Frame.disjoint,Frame.exclude,i,j,k,n,o,t,w,u,m] at ma ea eb tw
  exact ⟨ma,ea,eb,tw⟩

theorem AdSheet.triangle (ab : (cut G v).edge a b)
    (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (S.view a).triangle (S.view b) (S.view d) := by
  have g (u : V) : (S.view u).now.good ∧ (S.view u).mid.good :=
    ⟨(P.part_sub (run.ι ∘ S.χ) u).1,(Q.part_sub S.χ u).1⟩
  refine ViewPair.of_traverse (g _) (g _) (g _)
    ⟨S.link ab,S.link bd,S.link da,P.batch_mix (run.ι ∘ S.χ) ab bd da⟩
    ⟨Q.part_link S.χ ab,Q.part_link S.χ bd,Q.part_link S.χ da,Q.batch_mix S.χ ab bd da⟩ ?_
    ⟨S.back_leg ab bd da,S.back_leg bd da ab,S.back_leg da ab bd⟩
  exact ⟨P.leg_of_batch (Q := Q) run.bad S.go.1 S.mid ab bd da,
    P.leg_of_batch (Q := Q) run.bad S.go.1 S.mid bd da ab,
    P.leg_of_batch (Q := Q) run.bad S.go.1 S.mid da ab bd⟩

end Xinghan.Joint
