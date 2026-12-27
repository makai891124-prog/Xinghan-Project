import ThirteenCoreAway

/-! 四条不同物理边中至少三条的另一侧仍在图内。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Xinghan.Joint.Shore Pulse Surgery Core

variable {k k' : Bool} {U W Z T : Face V}

theorem outside_one {α : Type} (s : List α) (m : α → Prop) (nd : s.Nodup)
    (h : ∀ i ∈ s, ∀ r ∈ s, ¬m i → ¬m r → i = r) :
    s.length ≤ (s.filter (fun i => decide (m i))).length + 1 := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    by_cases g : m i
    · have k := ih nd (fun a p b q => h a (List.mem_cons_of_mem _ p) b (List.mem_cons_of_mem _ q))
      simpa [g] using k
    have p : s.filter (fun a => decide (m a)) = s := by
      apply List.filter_eq_self.mpr
      intro a f
      exact decide_eq_true (Classical.byContradiction fun n =>
        no ((h _ List.mem_cons_self _ (List.mem_cons_of_mem _ f) g n).symm ▸ f))
    simp [p,g]

theorem Panel.moves.three_across (mini : Surgery.minimum (cut G v) x fs)
    (t : P.tightRows) (out : P.outBC j) (h : P.moves j fs U) :
    ∃ s : List (Face V), 3 ≤ s.length ∧ s.Nodup ∧
      (∀ i ∈ s, P.moves j fs i ∧ P.acrossBC j fs i) ∧
      (∀ i ∈ s, ∀ r ∈ s, i ≠ r → i.2 ≠ r.2 ∧ i.2 ≠ r.2.swap) := by
  obtain ⟨s,_,l,nd,g,d⟩ := h.four_edges mini t out
  let m := fun i : Face V => ¬outer x i.2.1 i.2.2
  have thin : ∀ i ∈ s, ∀ r ∈ s, ¬m i → ¬m r → i = r := by
    intro i p r q b c
    have eq := ((g _ p).1.side mini out (not_not.mp b)).trans
      ((g _ q).1.side mini out (not_not.mp c)).symm
    exact Classical.byContradiction fun n => (d _ p _ q n).1 eq
  let f := fun i => @decide (m i) (Classical.propDecidable _)
  have k := outside_one s m nd thin
  refine ⟨s.filter f,by unfold f; omega,nd.filter _,?_,fun _ p _ q =>
    d _ (List.mem_filter.mp p).1 _ (List.mem_filter.mp q).1⟩
  intro i p
  obtain ⟨a,b⟩ := List.mem_filter.mp p
  exact ⟨g _ a,(g _ a).away mini out (@of_decide_eq_true (m i) (Classical.propDecidable _) b)⟩
end Xinghan.Joint
