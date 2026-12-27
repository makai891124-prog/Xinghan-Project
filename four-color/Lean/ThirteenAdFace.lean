import ThirteenAdMirror

/-! 在一整张三角面上统一换标，两个时间方向同时满足旧的局部引理。 -/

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

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.return_leg
    (ha : P.readable j θ a) (hb : P.readable j θ b) (hd : P.readable j θ d)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (run.view θ a).swap.leg (run.view θ b).swap (run.view θ d).swap := by
  have ma := Q.batch_disjoint (Q := P) run.bad run.go.2.1 (P.finite.2 _ _ ab).1
  have ea := Q.batch_exclude (Q := P) run.bad run.go.2.1 ab
  have eb := Q.batch_exclude (Q := P) run.bad run.go.2.1 ((cut G v).symm ab)
  have tw := Q.batch_witness (Q := P) run.bad run.go.2.1 ab bd da
  obtain ⟨i,j,k,n⟩ := run.prev_read ha
  obtain ⟨o,_,t,w⟩ := run.prev_read hb
  obtain ⟨u,m,_⟩ := run.prev_read hd
  simp only [Frame.disjoint,Frame.exclude,i,j,k,n,o,t,w,u,m] at ma ea eb tw
  exact ⟨ma,ea,eb,tw⟩

theorem AdRun.triangle
    (ha : P.readable j θ a) (hb : P.readable j θ b) (hd : P.readable j θ d)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (run.view θ a).triangle (run.view θ b) (run.view θ d) := by
  obtain ⟨s,t⟩ := P.slice_route Q run.ι ab bd da
  have r : Q.unmovedAD id := fun _ => Iff.rfl
  refine ViewPair.of_traverse ⟨(P.part_sub run.ι a).1,Q.frame_good a⟩
    ⟨(P.part_sub run.ι b).1,Q.frame_good b⟩ ⟨(P.part_sub run.ι d).1,Q.frame_good d⟩
    ⟨Frame.relabel_link s.1 θ,Frame.relabel_link s.2.1 θ,
     Frame.relabel_link s.2.2.1 θ,s.2.2.2⟩ t ?_
    ⟨run.return_leg ha hb hd ab bd da,run.return_leg hb hd ha bd da ab,
     run.return_leg hd ha hb da ab bd⟩
  exact ⟨P.leg_of_batch (Q := Q) run.bad run.go.1 r ab bd da,
    P.leg_of_batch (Q := Q) run.bad run.go.1 r bd da ab,
    P.leg_of_batch (Q := Q) run.bad run.go.1 r da ab bd⟩

noncomputable def AdRun.edge (θ : Bool) (a b : V) : Int :=
  (run.view θ a).index (run.view θ b)

theorem AdRun.skew (θ : Bool) (a b : V) :
    run.edge θ a b = -run.edge θ b a := ViewPair.reverse_index _ _

theorem AdRun.flat
    (ha : P.readable j θ a) (hb : P.readable j θ b) (hd : P.readable j θ d)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    run.edge θ a b + run.edge θ b d + run.edge θ d a = 0 :=
  ViewPair.flat_index (run.triangle ha hb hd ab bd da)

include run in
theorem AdRun.all_three
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (hit : P.touches j (a,b,d)) :
    P.readable j true a ∧ P.readable j true b ∧ P.readable j true d := by
  have ok {z w} (m : P.onBit j z) (e : (cut G v).edge z w) :
      P.readable j true w :=
    (P.on_ad_adjacent run.relation m e).imp_right .inl
  rcases hit with t|t|t
  · exact ⟨.inl t,ok t ab,ok t ((cut G v).symm da)⟩
  · exact ⟨ok t ((cut G v).symm ab),.inl t,ok t bd⟩
  exact ⟨ok t da,ok t ((cut G v).symm bd),.inl t⟩

end Xinghan.Joint
