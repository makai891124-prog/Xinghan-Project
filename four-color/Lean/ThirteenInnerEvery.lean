import ThirteenInnerTwin

/-! 三块的两种控制方式都强制一个预先选定的 BC 位在整块上翻向。 -/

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


def Panel.hasFlip (P : Panel G v x l f c) :=
  ∃ k a, a ∈ l ∧ P.onBit k a ∧ (P.frame a).bc ∧ P.allFlip k

theorem Panel.flip_of_bc (P : Panel G v x l f c) (ret : P.returnsAt j a)
    (bc : (P.frame a).bc) : P.allFlip j := by
  intro σ
  obtain ⟨τ,e,h⟩ := ret σ
  exact ⟨τ,e,Bool.eq_not_of_ne (fun y => (P.frame_good a).mp (h.mp y).1 bc)⟩

theorem Panel.flip_of_runs (r : AdRun P Q j p₀ q₀) (s : AdRun P R j (!p₀) (!q₀))
    (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) : P.hasFlip := by
  obtain ⟨a,b,d,h⟩ := r.some_inner wall surf
  exact ⟨k,a,(P.finite.2 _ _ (inner_edges surf h.1).2.1).1,h.2.1,
    .inl (wall.2.2 _ h.2.1).1,r.all_flip s wall surf⟩

theorem Panel.flip_tracked (h : P.trackedFork Q R fs)
    (surf : Surface (cut G v).edge x fs) : P.hasFlip := by
  obtain ⟨_,a,j,b,d,m,on,ret,_,ad|bc⟩ := h
  · obtain ⟨_,_,⟨k,w,_⟩,⟨r⟩,⟨s⟩⟩ := ad
    exact Panel.flip_of_runs r s w surf
  have y := (bc.1 a on).1
  exact ⟨j,a,m,on,y,P.flip_of_bc ret y⟩

theorem Trio.fixed_control (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (k : P.starFork Q R fs) : P.hasFlip := by
  obtain ⟨fork,a,j,b,d,m,on,ret,spec,ad|bc⟩ := k
  · obtain ⟨_,_,pass,again,_⟩ := fork.1
    obtain ⟨⟨r⟩,⟨s⟩⟩ := P.ad_legs Q R bad h.ab h.ac pass again
      (P.ad_sign on ad.1 ad.2) spec
    obtain ⟨k,t⟩ := r.wall fill surf
    exact Panel.flip_of_runs r s t surf
  have y := (bc.1 a on).1
  exact ⟨j,a,m,on,y,P.flip_of_bc ret y⟩

theorem Panel.flip_site (P : Panel G v x l f c) (h : P.allFlip k)
    (t : P.onBit k a) (m : (P.frame a).bc) (σ : Bits G v x l c) :
    (P.send (P.half σ) a = f B ↔ P.start σ a ≠ f B) ∧
    mask (P.send (P.half σ)) = mask c := by
  obtain ⟨τ,e,n⟩ := h σ
  have p := P.bc_two (P.frame_bc.mp m) σ
  have q := P.bc_two (P.frame_bc.mp m) τ
  have ne : P.start τ a ≠ P.start σ a := fun z =>
    (Bool.not_eq_self _).mp (n.symm.trans ((P.at_tag t _ _).mp z))
  rw [e]
  exact ⟨by grind only,(P.space_spec.mp (P.start_mem τ)).2⟩
end Xinghan.Joint
