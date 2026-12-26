import SharedBridge
import SharedPin

/-!
# 全表受阻时，一个四边表就排除 −25

不限制其他分量的边表长度、位数及负自环。
在同一张表中，该列的非零性固定，所以差分为十的倍数。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.CoherentTrap (Edge fire)

/-- 连通性来自三角面，固定性来自十步回返的单射。 -/
theorem Setup.square_persistent (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i)
    (s t : Bits G v x l c) :
    P.net fs t i = P.net fs s i ∨ P.net fs t i = -P.net fs s i := by
  have dir (r w : Bits G v x l c) (nz : P.net fs r i ≠ 0) :
      P.net fs w i = P.net fs r i ∨ P.net fs w i = -P.net fs r i := by
    obtain ⟨a,b,d,e,R,div⟩ := P.ring_orient (all r) surface sq nz
    exact P.pinned_parity (all r) (all w) surface R div (P.full_pin all surface R div)
      (P.middle_bridge (all r) surface R div)
  by_cases zero : P.net fs s i = 0
  · by_cases next : P.net fs t i = 0
    · exact .inl (next.trans zero.symm)
    have := dir t s next
    omega
  exact dir s t zero

theorem Setup.ten_gap (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (sq : P.square fs i)
    (s t : Bits G v x l c) : (10 : Int) ∣ P.net fs t i - P.net fs s i := by
  have := P.square_persistent all surface sq s t
  have := P.square_range (all s) surface sq
  omega

theorem Setup.no_minus25 (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (one : P.square fs i ∨ P.square fs j)
    (s : Bits G v x l c) : P.crossNet fs s i j ≠ -25 := by
  have dv : (10 : Int) ∣ P.crossNet fs s i j := by
    unfold Setup.crossNet
    rcases one with h|h
    · exact Int.dvd_mul_of_dvd_right (P.ten_gap all surface h _ _)
    · exact Int.dvd_mul_of_dvd_left (P.ten_gap all surface h _ _)
  omega

/-- 若只看到一份 −25，就有一份起点不能走满十步。 -/
theorem Setup.minus25_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (one : P.square fs i ∨ P.square fs j)
    (witness : P.crossNet fs σ i j = -25) : ∃ s, P.exitAt s := by
  apply byContradiction
  intro none
  exact P.no_minus25 (fun s => byContradiction fun n => none ⟨s,P.exit_of_dead n⟩)
    surface one σ witness

/-- 每个非零四边分量都会立即要求回翻。初始状态可以任取。 -/
theorem Setup.square_echo (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (mi : i ∈ P.bc) (sq : P.square fs i)
    (nz : P.net fs σ i ≠ 0) (s : Bits G v x l c) :
    Edge P.bc P.out (fun _ => True) i (s i) i (!(s i)) := by
  have moves (t) : t i ≠ P.out t i := by
    intro eq
    have off := P.net_zero fs eq.symm
    have := P.square_persistent all surface sq σ t
    omega
  refine ⟨mi,mi,s,trivial,trivial,rfl,moves s,Bool.eq_not_of_ne (Ne.symm (moves s)),?_,.inl rfl⟩
  simpa only [fire,ReturnOrder.set_at] using moves (fire P.out s i)

/-- 没有负自环时，四边分量无论有多少个都不能承担净量。 -/
theorem Setup.no_echo_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) : ∃ s, P.exitAt s := by
  apply byContradiction
  intro none
  have all (s) : P.live s := byContradiction fun n => none ⟨s,P.exit_of_dead n⟩
  let s : Bits G v x l c := fun _ => false
  have zero : (P.bc.map (P.net fs s)).sum = 0 := by
    apply SignCube.sum_zero
    intro k m
    exact byContradiction fun nz => no k m _ (P.square_echo all surface m (sq k m) nz s)
  rw [P.net_sum (all s) surface] at zero
  contradiction

end Xinghan.Joint
