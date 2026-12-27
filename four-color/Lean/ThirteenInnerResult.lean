import ThirteenInnerLimit

/-! 相同的控制位与分隔分量同时交给两个小块。 -/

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


def Panel.splitFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.trackedFork Q R fs ∧ P.fourClock ∧
  ((∃ a j, a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧ P.outBC j ∧
      P.allFlip j ∧ 14 ≤ (P.star j fs).length) ∨
   (P.splitOverlap Q ∧ P.splitOverlap R ∧
    ∃ a j k b d, a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧ P.adSign j b d ∧
      P.wallBC j k ∧ P.allFlip k ∧
      (∃ ls, SplitInto (P.wordStep j k fs) (P.word j k fs) ls ∧
        P.tenOn Q j k fs ls ∧ P.tenOn R j k fs ls) ∧
      Nonempty (AdRun P Q j b d) ∧ Nonempty (AdRun P R j (!b) (!d))))

theorem Trio.split_control (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (t : P.starFork Q R fs) :
    P.splitFork Q R fs := by
  have g := h.tracked_control bad surf fill (h.fourteen_control surf links t)
  refine ⟨g,h.clock_of_star bad surf fill t,?_⟩
  obtain ⟨_,a,j,b,d,m,on,ret,_,ad|bc⟩ := g
  · obtain ⟨_,_,⟨k,w,⟨ls,s⟩,both⟩,⟨r⟩,⟨q⟩⟩ := ad
    exact .inr ⟨r.overlap w surf,q.overlap w surf,a,j,k,b,d,m,on,ret,r.relation,w,
      r.all_flip q w surf,⟨ls,s,both _ s⟩,⟨r⟩,⟨q⟩⟩
  exact .inl ⟨a,j,m,on,ret,bc.1,P.flip_of_bc ret (bc.1 _ on).1,bc.2.2.2.2.1⟩

theorem Trio.three_split (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) :
    P.splitFork Q R fs ∨ Q.splitFork R P fs ∨ R.splitFork P Q fs := by
  rcases h.three_stars bad surf with t|t|t
  · exact .inl (h.split_control bad surf links fill t)
  · exact .inr (.inl (h.rot.split_control bad surf links fill t))
  exact .inr (.inr (h.rot.rot.split_control bad surf links fill t))

def Panel.joinedShort (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  (P.joinedOverlap Q ∨ P.joinedOverlap R) ∧
    (∀ j a, a ∈ l → P.onBit j a → P.outBC j → P.allFlip j → (P.star j fs).length < 14)

theorem Panel.no_joined_short (k : P.splitFork Q R fs) (s : P.joinedShort Q R fs) : False := by
  rcases k.2.2 with ⟨a,j,m,on,_,out,f,y⟩|⟨l,r,_⟩
  · exact Nat.not_lt_of_le y (s.2 _ _ m on out f)
  exact s.1.elim (Panel.no_join P l) (Panel.no_join P r)

theorem Trio.joined_double (h : Trio P Q R) (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (a : P.joinedShort Q R fs) (b : Q.joinedShort R P fs) (d : R.joinedShort P Q fs) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  rcases h.three_split bad surf links fill with t|t|t
  · exact Panel.no_joined_short t a
  · exact Panel.no_joined_short t b
  exact Panel.no_joined_short t d
end Xinghan.Joint
