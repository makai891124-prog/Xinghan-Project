import ThirteenAdHinge

/-! 正贡献落在同一个自由分量的有向边上，端点次序由原侧别决定。 -/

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


variable {ts : List (Joined V)} {y : Joined V}

def Panel.positiveBridge (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (fs : List (Face V)) (y : Joined V) :=
  P.bridgePair j fs y ∧
    if P.rSide y.src then (Q.frame y.src).current (Q.frame y.dst)
    else (Q.frame y.dst).current (Q.frame y.src)

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.positive_bridge (surf : Surface (cut G v).edge x fs)
    (h : P.bridgePair j fs y) (m : run.jump y.src y.dst = 1) :
    P.positiveBridge Q j fs y := by
  obtain ⟨p,q,r⟩ := edges_of_cyclic surf h.1
  exact ⟨h,(run.positive (θ := true) p q r h.2.2.1 (.inl h.2.2.2.1)).mp m⟩

theorem AdRun.paid_pos (surf : Surface (cut G v).edge x fs)
    (matchUp : P.pairedTurns fs ts) (m : y ∈ ts) (pos : run.paid y = 1) :
    P.positiveBridge Q j fs y ∨ P.positiveBridge Q j fs y.flip := by
  rcases run.bridge_either surf matchUp m (by omega) with ⟨l,h⟩|⟨r,h⟩
  · exact .inl (run.positive_bridge surf l (h.symm.trans pos))
  exact .inr (run.positive_bridge surf r (h.symm.trans pos))

noncomputable def AdRun.up (ts : List (Joined V)) :=
  (ts.filter (fun y => run.paid y == 1)).length

noncomputable def AdRun.down (ts : List (Joined V)) :=
  (ts.filter (fun y => run.paid y == -1)).length

theorem AdRun.excess (surf : Surface (cut G v).edge x fs) (matchUp : P.pairedTurns fs ts) :
    run.up ts = run.down ts + 2 := by
  have eq (xs : List (Joined V)) (sub : xs ⊆ ts) :
      (xs.map run.paid).sum = (run.up xs : Int) - (run.down xs : Int) := by
    induction xs with
    | nil => simp [up,down]
    | cons y xs ih =>
      have l := run.paid_bound surf matchUp (sub List.mem_cons_self)
      rw [List.map_cons,List.sum_cons,ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
      by_cases k : run.paid y = 1
      · simp [up,down,k]; omega
      by_cases n : run.paid y = -1
      · simp [up,down,n]; omega
      have z : run.paid y = 0 := by omega
      simp [up,down,z]
  have := run.total surf matchUp
  have := eq ts (fun _ m => m)
  omega

include run in
theorem AdRun.some_bridge (surf : Surface (cut G v).edge x fs) :
    ∃ y, P.positiveBridge Q j fs y := by
  obtain ⟨ts,m⟩ := P.pair_mobile surf
  have k := run.excess surf m
  have n : 0 < (ts.filter fun y => run.paid y == 1).length := by
    change 0 < run.up ts
    omega
  obtain ⟨y,l⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos n)
  obtain ⟨l,r⟩ := List.mem_filter.mp l
  rcases run.paid_pos surf m l (eq_of_beq r) with h|h
  · exact ⟨y,h⟩
  exact ⟨y.flip,h⟩

end Xinghan.Joint
