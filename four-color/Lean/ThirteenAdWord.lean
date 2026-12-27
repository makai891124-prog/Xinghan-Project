import ThirteenAdFocus

/-! 中间块的读数在同一条几何边表上求和。 -/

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

theorem Panel.track_loose (P : Panel G v x l f c) (wall : P.wallBC j k) {e : Face V}
    (m : P.track j k e) : P.loosePair e.1 e.2.1 :=
  ⟨wall.2.2 _ m.1,wall.2.2 _ m.2.1⟩

noncomputable def Panel.word (P : Panel G v x l f c) (j k : K G v x l c)
    (fs : List (Face V)) : List (Edge V) :=
  (((fs.flatMap rotateThree).filter fun e => decide (P.track j k e))).map cornerEdge

theorem Panel.word_eq (P : Panel G v x l f c) (j k : K G v x l c) (fs : List (Face V))
    (W : V → V → Int) :
    lineSum W (P.word j k fs) = ((fs.flatMap rotateThree).map (P.flagWeight j k W)).sum := by
  unfold word lineSum
  generalize fs.flatMap rotateThree = xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : P.track j k e <;>
      simp [h,flagWeight,cornerEdge,Function.comp_def] at ih ⊢ <;> first | exact ih | rw [ih]

theorem Panel.by_pairs (P : Panel G v x l f c)
    (wall : P.wallBC j k) (matchUp : P.pairedTurns fs ts) (W : V → V → Int) :
    lineSum W (P.word j k fs) = (ts.map (P.joinWeight j k W)).sum := by
  have f (xs : List (Face V)) :
      ((xs.filter (P.mobileEdges ∘ cornerEdge)).map (P.flagWeight j k W)).sum =
      (xs.map (P.flagWeight j k W)).sum := by
    induction xs with
    | nil => rfl
    | cons z rest ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      split
      · rw [List.map_cons,List.sum_cons,ih]
      next h =>
        have no : ¬P.track j k z := fun t => h (decide_eq_true (P.track_loose wall t))
        rw [ih]
        simp [flagWeight,no]
  have order : ((P.looseTurns fs).map (P.flagWeight j k W)).sum =
      ((ts.flatMap Joined.both).map (P.flagWeight j k W)).sum :=
    Ten.perm_sum (matchUp.map _)
  unfold looseTurns at order
  rw [P.word_eq, ←f,order]
  clear matchUp order
  induction ts with
  | nil => rfl
  | cons z rest ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp [Joined.both,joinWeight,Int.add_assoc]

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.here_pair (surf : Surface (cut G v).edge x fs)
    (wall : P.wallBC j k) (matchUp : P.pairedTurns fs ts) (m : y ∈ ts) :
    P.joinWeight j k Q.pulse y = run.paid y := by
  obtain ⟨u,v,w⟩ := P.paired_mem matchUp m
  by_cases h : P.onBit k y.src ∧ P.onBit k y.dst
  · obtain ⟨a,b,c⟩ := edges_of_cyclic surf u
    obtain ⟨d,e,f⟩ := edges_of_cyclic surf v
    have same : P.rSide y.src ↔ P.rSide y.dst := P.loose_side a w
    unfold Panel.joinWeight paid
    rw [run.adjusted a b c w h.1 h.2,run.adjusted d e f w.symm h.2 h.1,
      run.jump_skew y.dst y.src]
    simp only [same]
    split <;> omega
  have zero : run.paid y = 0 := by
    apply byContradiction
    intro ne
    rcases run.bridge_either surf matchUp m ne with ⟨t,_⟩|⟨t,_⟩
    · exact h (P.bridge_common wall.2.1 wall.1 surf t)
    exact h (P.bridge_common wall.2.1 wall.1 surf t).symm
  rw [zero]
  have noL : ¬P.track j k (y.src,y.dst,y.left) := fun f => h ⟨f.1,f.2.1⟩
  have noR : ¬P.track j k (y.dst,y.src,y.right) := fun f => h ⟨f.2.1,f.1⟩
  simp [Panel.joinWeight,Panel.flagWeight,noL,noR]

include run in
theorem AdRun.word_sum (surf : Surface (cut G v).edge x fs) (wall : P.wallBC j k) :
    lineSum Q.pulse (P.word j k fs) = 2 := by
  obtain ⟨ts,h⟩ := P.pair_mobile surf
  rw [P.by_pairs wall h, List.map_congr_left (f := P.joinWeight j k Q.pulse)
    (g := run.paid) (fun _ m => run.here_pair surf wall h m)]
  exact run.total surf h

end Xinghan.Joint
