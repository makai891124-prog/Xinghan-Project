import ThirteenLeaves

/-!
# 同一对块之间，五步连接和单次横向交换互斥

不必先限定块数。五步连接的见证可以取自同一块的另一份实现。
q 与 s 的两个相邻点在整块中保持各自的初色。
-/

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
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}

variable {S : List (V → Color)}

theorem Panel.separate_step (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (m : d₁ ∈ P.space) (step : Actual (cut G v).edge (lanePin x l) d₁ c')
    (σ : Bits G v x l c) : mask c' ≠ mask (P.half σ) := by
  intro same
  obtain ⟨d,old⟩ := P.space_spec.mp m
  have ch := Twin.chart_of_same P.chart d.2
  have h := (P.space_spec.mp (P.start_mem σ)).1
  have start := Twin.chart_of_same P.chart h.2
  have jam := P.stuck bad h.1 h.2
  obtain ⟨i,e,bi⟩ := Twin.old_b_neighbor h.1 start jam
  obtain ⟨k,z,ck⟩ := Twin.old_c_neighbor h.1 start jam
  have lostB := Twin.loses_neighbor P.wheel P.finite h.1 start P.pair jam e bi
  have lostC := Twin.loses_q_neighbor P.wheel P.finite h.1 start P.pair jam z ck
  have neq : f B ≠ f C := fun eq => nomatch P.chart.separate eq
  have stayB : d₁ i = f B := by
    have b' : mask d₁ i = (f B).1 :=
      (congrFun old i).trans (show (P.start σ i).1 = (f B).1 from congrArg Prod.fst bi)
    exact (Fixed.two_in_one_bit _ _ _ neq P.pair b').resolve_right (fun q =>
      d.1 _ _ e ((show d₁ (x s) = f C from ch.read s).trans q.symm))
  have stayC : d₁ k = f C :=
    (Twin.q_mask_c d.1 ch P.pair z).mpr
      ((congrFun old k).trans ((congrArg Prod.fst ck).trans P.pair.symm))
  have changed {j} (l₁ : mask (P.half σ) j ≠ mask (P.start σ) j) : c' j ≠ d₁ j :=
    fun t₁ => l₁ ((congrFun same.symm j).trans ((congrArg Prod.fst t₁).trans (congrFun old j)))
  obtain ⟨_,o,m₁,m₂,_,inside,_,turn⟩ := step
  have equal : m₁.1 = m₂.1 := by
    rcases Twin.must_use turn ⟨i,stayB,changed lostB⟩ with a|a <;>
      rcases Twin.must_use turn ⟨k,stayC,changed lostC⟩ with b|b
    · exact (neq (a.trans b.symm)).elim
    · rw [← a,← b]; exact P.pair
    · rw [← a,← b]; exact P.pair.symm
    · exact (neq (a.trans b.symm)).elim
  have masks : mask d₁ = mask c' := by
    rw [turn]
    exact (switch_projection_iff (cut G v).edge .fst inside).mpr equal
  exact lostB ((congrFun (masks.trans same).symm i).trans (congrFun old i))

theorem Panel.large_isolated (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (full : Full (cut G v).edge (lanePin x l) c S) (big : 2*P.space.length = S.length)
    (m : d₁ ∈ P.space) (step : Actual (cut G v).edge (lanePin x l) d₁ c') :
    c' ∈ P.space := by
  obtain ⟨_,good,same,_⟩ := step.common
  have ok := (P.space_spec.mp m).1
  have valid' : P.legal c' := ⟨good,fun i h => (same i h).trans (ok.2 i h)⟩
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  by_cases bit : mask c' u = mask c u
  · exact (P.from_space P (fun _ _ => rfl) u).exhaust bad ep eq full
      (Nat.le_of_eq big.symm) valid' bit
  obtain ⟨σ,h⟩ := (P.cell_other bad ep eq full big valid' bit).1
  exact (P.separate_step bad m step σ (congrArg mask h.symm)).elim

/-- 大块的每一份实现中，跨 AD、BC 的双色分量都能走到五圈。 -/
theorem Panel.large_pinned (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (full : Full (cut G v).edge (lanePin x l) c S) (big : 2*P.space.length = S.length)
    (m : d₁ ∈ P.space)
    (b d : Color) (ne : b.1 ≠ d.1) (mu : u ∈ l) (inPair : Kempe.Two d₁ b d u) :
    ∃ j, Kempe.Link (cut G v).edge d₁ b d u (x j) := by
  apply byContradiction
  intro no
  have free (z) (path : Kempe.Link (cut G v).edge d₁ b d u z) : ¬ lanePin x l z := by
    have table : z ∈ l := by
      induction path with
      | start => exact mu
      | step _ e _ _ =>
        exact e.elim (fun k => (P.finite.2 _ _ k).2) (fun k => (P.finite.2 _ _ k).1)
    rintro (off|⟨j,rfl⟩)
    · exact off table
    exact no ⟨j,path⟩
  have now := P.space_spec.mp m
  have step : Actual (cut G v).edge (lanePin x l) d₁
      (Kempe.switchAt (cut G v).edge d₁ b d u) :=
    ⟨now.1.1,u,b,d,fun e => ne (congrArg Prod.fst e),inPair,free,rfl⟩
  have then' := P.space_spec.mp (P.large_isolated bad rim full big m step)
  exact ne ((switch_projection_iff (cut G v).edge .fst inPair).mp (now.2.trans then'.2.symm))

end Xinghan.Joint
