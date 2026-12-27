import ThirteenPathPair

/-! 中间位决定两头的分隔位。固定中间朝向后，出发列仍可指定另一自由位。 -/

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

structure AdLine (run : AdRun P Q j p₀ q₀) (k : K G v x l c) (m : K G v x l c') : Prop where
  wall : P.wallBC j k
  out : Q.outBC m
  agree : ∀ η ρ, run.ι η k = run.ι ρ k ↔ η m = ρ m
  change : ∀ η, run.κ η k = !(run.ι η k)

theorem AdRun.to_line (run : AdRun P Q j p₀ q₀) (wall : P.wallBC j k)
    (out : Q.outBC m) (h : run.anti k m β γ) : AdLine run k m := by
  refine ⟨wall,out,?_,run.flip_of_anti h⟩
  intro η ρ
  have p := (h η).1
  have q := (h ρ).1
  have eq (a b x : Bool) (y : a = x ↔ b = x) : a = b := by
    by_cases t : a = x
    · exact t.trans (y.mp t).symm
    exact (Bool.eq_not_of_ne t).trans (Bool.eq_not_of_ne (fun e => t (y.mpr e))).symm
  exact ⟨fun t => eq _ _ β (by rw [p,q,t]),fun t => eq _ _ γ (by rw [←p,←q,t])⟩

theorem Panel.keep_off (P : Panel G v x l f c) (off : ¬P.onBit k a)
    (w : Bool) (σ : Bits G v x l c) :
    P.start (ReturnOrder.set k w σ) a = P.start σ a := by
  cases t : tag (cut G v).edge (lanePin x l) c a with
  | none => simp [start,realize,t,BitFiber.read]
  | some b =>
    have ne : b ≠ k := fun e => off (e ▸ t)
    exact (P.at_tag t _ _).mpr (ReturnOrder.set_off _ _ ne)

theorem Panel.not_common (P : Panel G v x l f c) (on : P.onBit k a)
    (l : (P.frame a).bc) (r : (P.frame b).ad) : ¬P.onBit k b :=
  fun h => (P.frame_good b).mp r ((P.trace_group (P.on_path on h)).2.mp l)

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

theorem Panel.put_other (P : Panel G v x l f c) (ad : (P.frame a).bc)
    (jAD : (P.onBit j a → (P.frame a).ad)) (σ τ : Bits G v x l c) (b : V) :
    ∃ ξ, ξ j = σ j ∧ P.start ξ a = P.start τ a ∧
      ((P.frame b).ad → P.start ξ b = P.start σ b) := by
  cases e : tag (cut G v).edge (lanePin x l) c a with
  | none =>
    refine ⟨σ,rfl,?_,fun _ => rfl⟩
    simp [start,realize,e,BitFiber.read]
  | some r =>
    have ne : j ≠ r := fun t => (P.frame_good a).mp (jAD (t.symm ▸ e)) ad
    exact ⟨ReturnOrder.set r (τ r) σ,ReturnOrder.set_off _ _ ne,
      (P.at_tag e _ _).mpr (ReturnOrder.set_at _ _ _),
      fun t => P.keep_off (P.not_common e ad t) _ _⟩

include line

theorem AdLine.switches (on : P.onBit k a) (η : Bits G v x l c') :
    P.start (run.ι η) a ≠ P.start (run.κ η) a := by
  rw [Ne,P.at_tag on,line.change η]
  exact Ne.symm (Bool.not_eq_self _).mp

theorem AdLine.last_agree (η ρ : Bits G v x l c') :
    run.κ η k = run.κ ρ k ↔ η m = ρ m := by
  rw [line.change,line.change,←line.agree]
  simp

theorem AdLine.recover {t : Bool} (g : P.rowSet j t ι)
    (eq : ∀ η ρ, ι η k = ι ρ k ↔ η m = ρ m)
    (on : Q.onBit m a) (bc : (P.frame a).bc)
    (ρ η : Bits G v x l c') (τ : Bits G v x l c) (b : V) :
    ∃ ξ, Q.start ξ a = Q.start ρ a ∧
      ((P.frame b).ad → P.start (ι ξ) b = P.start (ι η) b) ∧
      (¬P.onBit k a → P.start (ι ξ) a = P.start τ a) := by
  obtain ⟨σ,h,x,y⟩ := P.put_other bc (fun m => (run.relation _ m).1) (ι η) τ b
  obtain ⟨ξ,n⟩ := (g _).mp ((ReturnOrder.set_off (ι ρ k) σ line.wall.1).trans
    (h.trans (P.row_eq g η)))
  have e := (eq ξ ρ).mp (by rw [n,ReturnOrder.set_at])
  refine ⟨ξ,(Q.at_tag on _ _).mpr e,?_⟩
  rw [n]
  have off (ad : (P.frame b).ad) : ¬P.onBit k b :=
    fun t => (P.frame_good b).mp ad (.inl (line.wall.2.2 _ t).1)
  exact ⟨fun ad => (P.keep_off (off ad) _ _).trans (y ad),
    fun u => (P.keep_off u _ _).trans x⟩
end Xinghan.Joint
