import ThirteenPulseRate

/-! 中心邻点的实际记录。区分由整批强制的读数和在某一行出现的读数。 -/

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

open Pulse

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

theorem StarRun.Sole.distinct_ad (h : run.Sole u z) (k : (run.front a).now.ad) : a ≠ z := by
  intro g
  subst a
  exact (P.part_sub run.ι z).1.mp k (.inr h.cyan.1)

theorem StarRun.Sole.const_a (h : run.Sole u z) (e : (cut G v).edge u a)
    (m : (run.front a).now.la) : P.constant_neighbor u a A :=
  ⟨(cut G v).symm e,run.force_a m (h.outer e (h.distinct_ad (.inl m.1))).1⟩

theorem StarRun.Sole.const_d (h : run.Sole u z) (e : (cut G v).edge u a)
    (m : (run.front a).now.ld) : P.constant_neighbor u a D :=
  ⟨(cut G v).symm e,run.force_d m (h.outer e (h.distinct_ad (.inr m.1))).1⟩

theorem StarRun.Sole.only_c (h : run.Sole u z) (e : (cut G v).edge u a)
    (m : (run.front a).now.lc) : a = z := by
  apply Classical.byContradiction
  intro k
  exact (P.frame_good a).mp (h.outer e k).1 (.inr ((P.part_sub run.ι a).2.2.2.1 m.1))

theorem StarRun.Sole.tape (h : run.Sole u z) (e : (cut G v).edge u a)
    (r : Bits G v x l c') :
    (run.front a).readout (P.history (run.ι r) a) (Q.history r a) ∧
      firstArc (P.history (run.ι r) a) ∧ firstArc (Q.history r a) := by
  have m := (P.finite.2 _ _ e).2
  exact ⟨P.row_readout Q run.bad run.go run.cut_pair (P.adjacent_row run.out h.left.1 e) m r,
    (P.open_time (P.all_live_of_bad run.bad _) m).arc,
    (Q.open_time (Q.all_live_of_bad run.bad _) m).arc⟩

theorem StarRun.mid_c (run : StarRun P Q R j p₀ q₀) (m : (run.front a).mid.c) :
    ∃ r, Q.history r a 0 = C := by
  obtain ⟨r,g⟩ := m
  have f₀ : f (Q.history r a 0) = Q.start r a :=
    Q.history_ink (Q.all_live_of_bad run.bad _) 0 (by decide) a
  exact ⟨r,Q.chart.separate (f₀.trans g)⟩

theorem StarRun.mid_b (run : StarRun P Q R j p₀ q₀) (mu : a ∈ l)
    (m : (run.front a).mid.b) : ∃ r, P.history (run.ι r) a 4 = D :=
  (P.batch_four (Q := Q) run.bad run.go.1 mu).2.2.2.mp m

end Xinghan.Joint
