import ThirteenPathOdd

/-! 从两处面出现提取同一个自由 BC 分量上的奇数环绕与实际经过的边。 -/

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

def Panel.forcedCrossing (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (m : K G v x l c') (d w : V) :=
  canTravel (P.corridor Q m) d w ∧
    ∀ es, Travel (P.corridor Q m) d w es → P.oddCuts es ∧
      P.transit Q m es Frame.la Frame.ld ∧ P.transit Q m es Frame.ld Frame.lb ∧
      P.transit Q m es Frame.lc Frame.la

def Panel.fifthPath (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (fs : List (Face V)) :=
  ∃ m a b d u z w, Q.outBC m ∧ Q.allFlip m ∧ P.innerFace Q j k fs a b d ∧
    P.innerFace Q j k fs u z w ∧ P.markB a = 0 ∧ P.markB u = 1 ∧ d ≠ w ∧
    (P.frame d).root ∧ (P.frame w).root ∧ P.forcedCrossing Q m d w

include run in
theorem AdRun.route (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (fill : TriangleSpan (cut G v).edge) : P.fifthPath Q j k fs := by
  have eq := run.fixed_return surf fill
  obtain ⟨m,β,γ,out,anti,_,a,b,d,u,z,w,h,r,t,s,ne,p,q,_⟩ := run.paired_gaps wall surf
  have M := run.to_line wall out anti
  have first := Panel.walk_change (T := fun u => (P.frame u).ad) p
    (fun _ e => run.inward_ad e)
  refine ⟨m,a,b,d,u,z,w,out,M.next_flip eq,h,t,r,s,ne,run.inner_pin wall surf h eq,
    run.inner_pin wall surf t eq,Panel.corridor_way (fill.supported first q),fun es way => ?_⟩
  have odd := M.odd_cuts surf eq h t (by omega) way
  exact ⟨odd,M.passages way odd⟩

def Panel.controlCase (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.splitFork Q R fs ∧
    ((∃ a j, a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧ P.outBC j ∧
      P.allFlip j ∧ 14 ≤ (P.star j fs).length) ∨
    (∃ a j k b, a ∈ l ∧ P.onBit j a ∧ P.rSide a ∧ P.wallBC j k ∧ P.allFlip k ∧
      P.fifthPath Q j k fs ∧ P.fifthPath R j k fs ∧
      Nonempty (AdRun P Q j b b) ∧ Nonempty (AdRun P R j (!b) (!b))))

theorem Panel.from_split (h : P.splitFork Q R fs) (surf : Surface (cut G v).edge x fs)
    (fill : TriangleSpan (cut G v).edge) : P.controlCase Q R fs := by
  refine ⟨h,?_⟩
  rcases h.2.2 with y|⟨_,_,a,j,k,b,d,m,on,_,_,wall,flip,_,⟨r⟩,⟨s⟩⟩
  · exact .inl y
  have e := r.fixed_return surf fill
  subst d
  exact .inr ⟨a,j,k,b,m,on,r.must_inside surf fill on,wall,flip,
    r.route wall surf fill,s.route wall surf fill,⟨r⟩,⟨s⟩⟩

theorem Trio.three_paths (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) :
    P.controlCase Q R fs ∨ Q.controlCase R P fs ∨ R.controlCase P Q fs := by
  rcases h.three_split bad surf links fill with t|t|t
  · exact .inl (Panel.from_split t surf fill)
  · exact .inr (.inl (Panel.from_split t surf fill))
  exact .inr (.inr (Panel.from_split t surf fill))

end Xinghan.Joint
