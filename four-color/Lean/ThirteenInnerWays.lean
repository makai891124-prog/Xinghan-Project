import ThirteenInnerParity
import ThirteenOutside

/-! 两个内侧第三点在 P 的同一个 AD 分量中，也在 Q 的同一个 BC 分量中。 -/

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


theorem Panel.trace_group (P : Panel G v x l f c) (w : Reach (cut G v).edge c a b) :
    ((P.frame a).ad ↔ (P.frame b).ad) ∧ ((P.frame a).bc ↔ (P.frame b).bc) := by
  rw [P.frame_ad,P.frame_ad,P.frame_bc,P.frame_bc,mask_along w]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Panel.tag_walk (P : Panel G v x l f c) (l : P.onBit j a) (r : P.onBit j b) :
    Walk (cut G v).edge (P.onBit j) a b := by
  refine trace_inside (P.on_path l r) ?_
  intro u w
  exact (tag_eq _ w).symm.trans l

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.same_ad (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (one : P.innerFace Q j k fs a b d) (two : P.innerFace Q j k fs u z w) :
    Reach (cut G v).edge c d w := by
  obtain ⟨t,ka,kb,id,_⟩ := one
  obtain ⟨t',ku,kz,iw,_⟩ := two
  obtain ⟨ba,ad,db⟩ := inner_edges surf t
  obtain ⟨zu,uw,wz⟩ := inner_edges surf t'
  have s := (P.local_mix ba ad db ⟨wall.2.2 _ kb,wall.2.2 _ ka⟩).2
  have y := (P.local_mix zu uw wz ⟨wall.2.2 _ kz,wall.2.2 _ ku⟩).2
  have path := P.pass_reach (a := b)
    (.inr (P.frame_free.mpr (.inr (wall.2.2 _ kb)))) (P.on_path kb kz)
  have same := s.symm.trans ((P.region_same path).trans y)
  rcases id with ⟨p,r⟩|⟨p,r⟩ <;> rcases iw with ⟨q,v⟩|⟨q,v⟩
  · exact P.on_path p q
  · exact (r (same.mpr v)).elim
  · exact (v (same.mp r)).elim
  have hs := P.all_live_of_bad run.bad (fun _ => false)
  have l := (P.frame_root hs (P.finite.2 _ _ ad).2).mp ⟨r,p⟩
  have n := (P.frame_root hs (P.finite.2 _ _ uw).2).mp ⟨v,q⟩
  exact (Reduction.reverse_walk l).append n

theorem AdRun.same_walk (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (one : P.innerFace Q j k fs a b d) (two : P.innerFace Q j k fs u z w) :
    Walk (cut G v).edge (P.inward j) d w := by
  refine trace_inside (run.same_ad wall surf one two) ?_
  intro u path
  have s := one.2.2.2.1
  have h : (P.frame d).ad := s.elim (fun f => (run.relation _ f.1).1) (fun f => f.1.1)
  have g := (P.trace_group path).1.mp h
  have side := P.region_same (P.pass_reach (.inl (P.frame_ad.mp h)) path)
  have eq : P.onBit j d ↔ P.onBit j u := by unfold Panel.onBit; rw [tag_eq (lanePin x l) path]
  rcases s with ⟨o,n⟩|⟨o,n⟩
  · exact .inl ⟨eq.mp o,fun t => n (side.mpr t)⟩
  refine .inr ⟨⟨g,?_⟩,side.mp n⟩
  intro free
  have k := (P.frame_free (u := u)).mpr (.inl free)
  rw [←tag_eq (lanePin x l) path] at k
  exact o.2 ((P.frame_free.mp k).resolve_right (fun y => (P.frame_good d).mp h (.inl y.1)))
end Xinghan.Joint
