import Reroute
import DiagonalSum

/-!
# 用容斥检验整圈
不固定某一种择路算法。每个区域可以有支路，也允许区域表重叠。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

open Xinghan.Sieve (count hit first full)

noncomputable def atLap (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (i : Nat) :=
  Return.run (aligned w hs bad) z i

theorem atLap_same (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (i : Nat) :
    (atLap w hs bad z i).val ∘ x = z.val ∘ x := by
  induction i with
  | zero => rfl
  | succ i ih => exact (aligned_rim w hs bad _).trans ih

def event (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (rgn : V → Prop) (i : Nat) :=
  active w (atLap w hs bad z i) rgn

def CoversPeriod (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (n : Nat) (rs : List (V → Prop)) :=
  ∀ i, i < n → ∃ rgn ∈ rs, event w hs bad z rgn i

/-- 不依赖选路算法，总能获得有限覆盖。 -/
theorem period_cover (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (n : Nat) :
    ∃ rs, CoversPeriod w hs bad z n rs := by
  let region := fun i => lane w (atLap w hs bad z i)
  refine ⟨(List.range n).map region,?_⟩
  intro i hi
  exact ⟨region i, List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,
    old_route w bad _,fun _ h => h⟩

theorem event_apart (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (rgn : V → Prop) (i : Nat) :
    event w hs bad z rgn i → ¬ event w hs bad z rgn (i+1) :=
  apart w hs bad (atLap w hs bad z i) rgn

theorem frequency (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) {n : Nat} (back : atLap w hs bad z n = z)
    (rgn : V → Prop) : 2 * count (List.range n) (event w hs bad z rgn) ≤ n := by
  apply Sieve.isolated_count
  · unfold event
    rw [back]
    rfl
  · exact fun i _ => event_apart w hs bad z rgn i

/-- 全阶交叠的交错和恰等于周期，第一阶总容量须容纳整个周期。 -/
theorem coverage (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) {n : Nat} (back : atLap w hs bad z n = z)
    {rs : List (V → Prop)} (cover : CoversPeriod w hs bad z n rs) :
    full (List.range n) rs (event w hs bad z) = n ∧ n ≤ rs.length * (n/2) ∧
      (n % 2 = 1 → 3 ≤ rs.length) := by
  have closed : ∀ rgn ∈ rs, event w hs bad z rgn n ↔ event w hs bad z rgn 0 := by
    intro rgn _
    unfold event
    rw [back]
    rfl
  have sep := fun rgn (_ : rgn ∈ rs) i (_ : i < n) => event_apart w hs bad z rgn i
  refine ⟨?_,Sieve.period_bound _ _ _ cover closed sep,Sieve.three_if_odd _ _ _ cover closed sep⟩
  rw [← Sieve.inclusion_exclusion,Sieve.count_all (P := hit rs (event w hs bad z)) (fun i hi => cover i (List.mem_range.mp hi)),
    List.length_range]

theorem alternate (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) {n : Nat} (back : atLap w hs bad z n = z)
    (a b : V → Prop) (cover : CoversPeriod w hs bad z n [a,b]) :
    n % 2 = 0 ∧ ∀ i, i < n →
      (event w hs bad z a i ↔ ¬ event w hs bad z b i) ∧
      (event w hs bad z a (i+1) ↔ event w hs bad z b i) ∧
      (event w hs bad z b (i+1) ↔ event w hs bad z a i) := by
  have closed (rgn) : event w hs bad z rgn n ↔ event w hs bad z rgn 0 := by
    unfold event
    rw [back]
    rfl
  have all i (hi : i < n) : event w hs bad z a i ∨ event w hs bad z b i := by
    obtain ⟨rgn,h,e⟩ := cover i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun ha => .inl (ha ▸ e)) (fun hb => .inr (hb ▸ e))
  have ans := Sieve.two_alternate n _ _ all (closed a) (closed b)
    (fun i _ => event_apart w hs bad z a i) (fun i _ => event_apart w hs bad z b i)
  exact ⟨ans.1,ans.2.2.2⟩

end Xinghan.Fixed
