import ThirteenPathTransfer

/-! 分隔位挡住所有接到五圈的同组路。控制分量旁的 BC 点也必须自由。 -/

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

theorem Panel.pinned_escape (P : Panel G v x l f c) (k : K G v x l c)
    (mem : a ∈ l) (pin : tag (cut G v).edge (lanePin x l) c a = none) :
    P.nearRim k a := by
  have stuck : ¬Free (cut G v).edge (lanePin x l) c a := by
    intro r
    simp [tag,r] at pin
  unfold Free at stuck
  obtain ⟨z,h⟩ := not_forall.mp stuck
  obtain ⟨path,on⟩ := Classical.not_imp.mp h
  have m : z ∈ l := by
    induction path with
    | start => exact mem
    | step _ e _ _ =>
      exact e.elim (fun b => (P.finite.2 _ _ b.1).2) (fun b => (P.finite.2 _ _ b.1).1)
  obtain ⟨i,rfl⟩ := (not_not.mp on).resolve_left (not_not.mpr m)
  refine ⟨i,trace_inside path ?_⟩
  intro u r
  unfold onBit
  rw [←tag_eq _ r,pin]
  simp

theorem Panel.next_mobile (P : Panel G v x l f c) (wall : P.wallBC j k)
    (on : P.onBit j b) (bc : (P.frame a).bc) (e : (cut G v).edge a b) :
    (P.frame a).mobileBC := by
  cases g : tag (cut G v).edge (lanePin x l) c a with
  | some u => exact P.free_on g bc
  | none =>
    have no : ¬P.onBit k b := fun t => wall.1 (Option.some.inj (on.symm.trans t))
    have u : ¬P.onBit k a := by unfold onBit; rw [g]; simp
    obtain ⟨i,h⟩ := (P.far_iff e u no).mp (P.pinned_escape k (P.finite.2 _ _ e).1 g)
    obtain ⟨z,t,p⟩ := wall.2.1 b on i _ h
    exact (p t).elim

theorem AdRun.inward_ad (run : AdRun P Q j p₀ q₀) (h : P.inward j a) : (P.frame a).ad :=
  h.elim (fun t => (run.relation _ t.1).1) (fun t => t.1.1)

theorem AdRun.next_inside (run : AdRun P Q j p₀ q₀)
    (on : P.onBit j a) (bc : (P.frame b).ad) (e : (cut G v).edge a b) :
    P.onBit j b := by
  have ta := P.frame_ad.mp (run.relation _ on).1
  have tb := P.frame_ad.mp bc
  have same : mask c a = mask c b := by
    cases h : mask c a <;> cases m : mask c b <;> cases g : (f B).1 <;> grind only
  have path : Reach (cut G v).edge c a b := (here _ _ _).step (.inl ⟨e,same⟩) trivial
  exact (tag_eq _ path).symm.trans on
end Xinghan.Joint
