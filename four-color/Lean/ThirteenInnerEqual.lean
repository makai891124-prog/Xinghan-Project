import ThirteenInnerClock

/-! 任意无重复的全表都严格四等分。每个输入各沿一次真实五步映入下一份。 -/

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


variable {S : List (V → Color)}

noncomputable def Panel.phaseList (P : Panel G v x l f c) (a : V)
    (S : List (V → Color)) (r : Nat) := S.filter (fun d => P.fourPhase a d == r)

theorem Panel.phase_mem (P : Panel G v x l f c) (a : V) (S : List (V → Color)) (r : Nat)
    (d : V → Color) : d ∈ P.phaseList a S r ↔ d ∈ S ∧ P.fourPhase a d = r := by
  simp [phaseList]

theorem Panel.phase_total (P : Panel G v x l f c) (a : V) (S : List (V → Color)) :
    (P.phaseList a S 0).length + (P.phaseList a S 1).length +
    (P.phaseList a S 2).length + (P.phaseList a S 3).length = S.length := by
  induction S with
  | nil => rfl
  | cons d s ih =>
    have h := P.phase_lt a d
    have f : P.fourPhase a d = 0 ∨ P.fourPhase a d = 1 ∨
        P.fourPhase a d = 2 ∨ P.fourPhase a d = 3 := by omega
    unfold phaseList at *
    rcases f with e|e|e|e <;> simp [e] <;> omega

theorem Panel.phase_le (P : Panel G v x l f c) (bad : ¬DoubleUse G v)
    (step : P.isDial a) (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S)
    (r : Nat) :
    (P.phaseList a S r).length ≤ (P.phaseList a S ((r+1)%4)).length := by
  have ok {r d} (m : d ∈ P.phaseList a S r) : P.legal d :=
    (full d).mp ((P.phase_mem _ _ _ d).mp m).1
  have f : (P.phaseList a S r).Nodup := nd.filter _
  have n := Twin.inject_on_list f P.send (fun _ h _ t => P.send_inj bad (ok h) (ok t))
  rw [←List.length_map (f := P.send)]
  apply n.length_le_of_subset
  intro u m
  obtain ⟨d,q,rfl⟩ := List.mem_map.mp m
  refine (P.phase_mem _ _ _ _).mpr ⟨(full _).mpr (P.send_legal bad (ok q)),?_⟩
  rw [step _ (ok q),((P.phase_mem _ _ _ d).mp q).2]

theorem Panel.phase_size (P : Panel G v x l f c) (bad : ¬DoubleUse G v)
    (step : P.isDial a) (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S)
    (r : Nat) (hr : r < 4) : 4 * (P.phaseList a S r).length = S.length := by
  have h := P.phase_le bad step nd full 0
  have y := P.phase_le bad step nd full 1
  have j := P.phase_le bad step nd full 2
  have k := P.phase_le bad step nd full 3
  simp only [Nat.reduceAdd,Nat.reduceMod] at h y j k
  have t := P.phase_total a S
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> omega

theorem Panel.clock_parts (P : Panel G v x l f c) (bad : ¬DoubleUse G v) (h : P.fourClock) :
    ∃ a S, P.isDial a ∧ S.Nodup ∧ Full (cut G v).edge (lanePin x l) c S ∧
      ∀ r < 4, 4 * (P.phaseList a S r).length = S.length := by
  obtain ⟨_,a,_,_,_,_,step,_⟩ := h
  obtain ⟨T,full⟩ := finite_full (laneSupport x l) (cut G v).edge c
  obtain ⟨S,_,nd,mem⟩ := Clauses.select_unique T (fun _ => True)
  have f : Full (cut G v).edge (lanePin x l) c S :=
    fun d => by simpa only [mem d,and_true] using full d
  exact ⟨a,S,step,nd,f,P.phase_size bad step nd f⟩
end Xinghan.Joint
