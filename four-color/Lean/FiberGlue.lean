import FiberJam
import Matched

/-! 所有有名边界实现的联合判据。只要求一个组留下一份实现。 -/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Seat
variable {l : List V} {x : Seat → V} {b : V → Color} {rs : List (V → Color)}
  {G : Graph V}

def Gap (E : V → V → Prop) (pin : V → Prop) (x : Seat → V) (b : V → Color) :=
  ∃ d, Proper E d ∧ Same pin b d ∧ ¬ Jam E x b d

theorem gap_iff (hs : EdgeTable E l) (rep : Reps E pin b rs) :
    Gap E pin x b ↔ ∃ c ∈ rs, Clauses.Exit (compile E pin c (tests E l x b)) := by
  constructor
  · rintro ⟨d,hd,sd,away⟩
    obtain ⟨c,m,cell⟩ := (split_all (d := d) rep).mp ⟨hd,sd⟩
    exact ⟨c,m,(exit_cell (rep.good c m).1 _).mpr ⟨d,cell,mt (jam_iff hs x b).mp away⟩⟩
  · rintro ⟨c,m,ex⟩
    obtain ⟨d,cell,away⟩ := (exit_cell (rep.good c m).1 _).mp ex
    obtain ⟨hd,sd⟩ := (split_all rep).mpr ⟨c,m,cell⟩
    exact ⟨d,hd,sd,mt (jam_iff hs x b).mpr away⟩

theorem gap_ie (hs : EdgeTable E l) (support : ∀ i, ¬ pin i → i ∈ l) (rep : Reps E pin b rs) :
    Gap E pin x b ↔ ∃ c ∈ rs,
      covered support E c (tests E l x b) < (2 : Int) ^ (ids support E c).length := by
  simp only [strict_iff,gap_iff hs rep]

theorem gap_surgery (hs : EdgeTable E l) (support : ∀ i, ¬ pin i → i ∈ l)
    (rep : Reps E pin b rs) :
    Gap E pin x b ↔ ∃ c ∈ rs,
      Clauses.reduce (ids support E c) (compile E pin c (tests E l x b)) = [] := by
  simp only [gap_ie hs support rep,ie_surgery]

theorem count_map {I J : Type} (L : List I) (f : I → J) (P : J → Prop) :
    Sieve.count (L.map f) P = Sieve.count L (fun i => P (f i)) := by
  simp [Sieve.count,Sieve.restrictTo,List.filter_map,Function.comp_def]

theorem covered_count (hs : EdgeTable E l) (support : ∀ i, ¬ pin i → i ∈ l)
    (x : Seat → V) (b c : V → Color) :
    covered support E c (tests E l x b) =
      (Sieve.count (block support E c) (Jam E x b) : Int) := by
  rw [covered,← Sieve.inclusion_exclusion,block,count_map]
  exact congrArg Int.ofNat (Sieve.count_congr (fun σ _ => (hits_iff _ σ).trans (jam_iff hs x b)))

theorem total_count (hs : EdgeTable E l) (support : ∀ i, ¬ pin i → i ∈ l)
    (x : Seat → V) (b : V → Color) (rs : List (V → Color)) :
    (rs.map fun c => covered support E c (tests E l x b)).sum =
      (Sieve.count (rs.flatMap (block support E)) (Jam E x b) : Int) := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,covered_count hs,ih,List.flatMap_cons]
    simp [Sieve.count,Sieve.restrictTo]

theorem gap_wins (w : Fixed.Wheel G v x) (rim : ∀ j, pin (x j)) (eq : b (x p) = b (x r))
    (gap : Gap (cut G v).edge pin x b) : DoubleUse G v := by
  obtain ⟨d,hd,sd,away⟩ := gap
  have h : d (x p) = d (x r) := (sd _ (rim p)).trans (eq.trans (sd _ (rim r)).symm)
  rcases Reduction.colorable_or_hub w.planar w.rim (w.ring p) (w.ring q) (w.ring r)
    (w.ring s) (w.ring t) hd h with win|blocked
  · exact (Reduction.double_iff w.rim rfl).mpr win
  · apply False.elim
    apply away
    simp only [Jam,← sd _ (rim p),← sd _ (rim q),← sd _ (rim s),← sd _ (rim t)]
    exact blocked.2

theorem exit_wins (w : Fixed.Wheel G v x) (rim : ∀ j, pin (x j)) (eq : b (x p) = b (x r))
    (hs : EdgeTable (cut G v).edge l) (hc : Fixed.Good G v c) (sc : Same pin b c)
    (ex : Clauses.Exit (compile (cut G v).edge pin c (tests (cut G v).edge l x b))) :
    DoubleUse G v := by
  obtain ⟨d,cell,away⟩ := (exit_cell hc _).mp ex
  exact gap_wins w rim eq ⟨d,cell.1,fun u h => (cell.2.1 u h).trans (sc u h),
    mt (jam_iff hs x b).mpr away⟩

theorem sparse_wins (w : Fixed.Wheel G v x) (rim : ∀ j, pin (x j)) (eq : b (x p) = b (x r))
    (hs : EdgeTable (cut G v).edge l) (hc : Fixed.Good G v c) (sc : Same pin b c)
    (support : ∀ i, ¬ pin i → i ∈ l)
    (sparse : ∀ M, M.Sublist (compile (cut G v).edge pin c (tests (cut G v).edge l x b)) →
      M.Nodup → Clauses.Irredundant M →
      M.length ≤ Sieve.count (ids support (cut G v).edge c) (fun i => Clauses.Used i M)) :
    DoubleUse G v :=
  exit_wins w rim eq hs hc sc (Clauses.exit_of_private_hall (ids_nd support _ _) sparse)

theorem obstruction (w : Fixed.Wheel G v x) (rim : ∀ j, pin (x j)) (eq : b (x p) = b (x r))
    (hs : EdgeTable (cut G v).edge l) (support : ∀ i, ¬ pin i → i ∈ l)
    (bad : ¬ DoubleUse G v) (hc : Fixed.Good G v c) (sc : Same pin b c) :
    ∃ M, M.Sublist (compile (cut G v).edge pin c (tests (cut G v).edge l x b)) ∧
      M.Nodup ∧ ¬ Clauses.Exit M ∧ Clauses.Irredundant M ∧
      Sieve.count (ids support (cut G v).edge c) (fun i => Clauses.Used i M) < M.length :=
  Clauses.tarsi_core (ids_nd support _ _) (mt (exit_wins w rim eq hs hc sc) bad)

end Xinghan.BitFiber
