import SharedExclusion
import SharedShort
import SharedLength

/-!
# 剩下的非零绕量需要至少六条对边

长度按有向重数计算。短表即使散成多条回路，也能消去。
有邻点连通时逐份初态消去，无此条件时在全表受阻下排除 −25。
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

def Setup.short (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c) :=
  (fs.flatMap (P.collarAt i)).length < 6

theorem Setup.short_form (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (small : P.short fs i) :
    P.net fs σ i = 0 ∨ P.square fs i := by
  obtain ⟨pos,neg,order,left,right⟩ := P.collar_margins hs surface i
  have len : pos.length = neg.length := by simpa using left.length_eq
  have bd : pos.length ≤ 2 := by
    unfold Setup.short at small
    rw [order.length_eq,List.length_append,List.length_map] at small
    omega
  rcases short_pairing pos neg bd left right with p|⟨a,b,d,e,R⟩
  · left
    let W := fun t : Ten.Edge V => P.weight σ t.1 t.2
    have balance := Ten.sum_opposite W (P.weight_skew σ) neg
    rw [P.collar_sum hs surface,Ten.perm_sum (order.map W),List.map_append,List.sum_append,
      Ten.perm_sum (p.map W),balance]
    omega
  · exact .inr ⟨a,b,d,e,order.trans R⟩

theorem Setup.short_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : P.short fs i) : P.net fs σ i = 0 :=
  (P.short_form hs surface small).elim id (P.disk_zero hs surface links)

/-- 两份行记录足以消掉一个交叉因子。 -/
theorem Setup.short_cross (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (hs : P.live σ) (one : (P.short fs i ∧ P.live (toggleAt j σ)) ∨
      (P.short fs j ∧ P.live (toggleAt i σ))) : P.crossNet fs σ i j = 0 := by
  rcases one with ⟨sq,ht⟩|⟨sq,ht⟩ <;>
    simp [Setup.crossNet,P.short_zero hs surface links sq,P.short_zero ht surface links sq]

/-- 不要求顶点周围的面相连，代价是要在整张表上反设。 -/
theorem Setup.short_no_minus25 (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (one : P.short fs i ∨ P.short fs j)
    (s : Bits G v x l c) : P.crossNet fs s i j ≠ -25 := by
  by_cases sq : P.square fs i ∨ P.square fs j
  · exact P.no_minus25 all surface sq s
  have off := not_or.mp sq
  rcases one with small|small
  · have z (t) := (P.short_form (all t) surface small).resolve_right off.1
    simp [Setup.crossNet,z]
  · have z (t) := (P.short_form (all t) surface small).resolve_right off.2
    simp [Setup.crossNet,z]

theorem Setup.short_wins (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (one : P.short fs i ∨ P.short fs j)
    (cross : P.crossNet fs σ i j = -25) : DoubleUse G v := by
  apply byContradiction
  intro bad
  exact P.short_no_minus25 (fun _ => byContradiction fun n => bad (P.wins (P.exit_of_dead n)))
    surface one σ cross

/-- 总绕数二全部由长表承担。 -/
theorem Setup.long_sum (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    ((P.bc.filter fun i => decide (6 ≤ (fs.flatMap (P.collarAt i)).length)).map
      (P.net fs σ)).sum = 10 := by
  have same (L : List (K G v x l c)) :
      ((L.filter fun i => decide (6 ≤ (fs.flatMap (P.collarAt i)).length)).map
        (P.net fs σ)).sum = (L.map (P.net fs σ)).sum := by
    induction L with
    | nil => rfl
    | cons k L ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      split
      · rw [List.map_cons,List.sum_cons,ih]
      next n =>
        have z := P.short_zero hs surface links (i := k)
          (Nat.lt_of_not_ge fun h => n (decide_eq_true h))
        rw [ih,z,Int.zero_add]
  exact (same P.bc).trans (P.net_sum hs surface)

theorem Setup.short_exit (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (small : ∀ k ∈ P.bc, P.short fs k)
    (s : Bits G v x l c) : P.exitAt s := by
  apply P.exit_of_dead
  intro hs
  have zero : (P.bc.map (P.net fs s)).sum = 0 :=
    SignCube.sum_zero (fun k m => P.short_zero hs surface links (small k m))
  rw [P.net_sum hs surface] at zero
  contradiction

theorem Setup.short_double (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (small : ∀ k ∈ P.bc, P.short fs k) :
    DoubleUse G v :=
  P.wins (P.short_exit surface links small (fun _ => false))

/-- 若没有双重复用，任何一次 −25 都要牵涉两张至少六项的偶长表。 -/
theorem Setup.long_pair (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bad : ¬ DoubleUse G v)
    (cross : P.crossNet fs σ i j = -25) :
    ∀ k, k = i ∨ k = j → ∃ n : Nat, 3 ≤ n ∧ (fs.flatMap (P.collarAt k)).length = 2 * n := by
  intro k mem
  have hs : P.live σ := byContradiction fun n => bad (P.wins (P.exit_of_dead n))
  obtain ⟨n,eq⟩ := P.collar_even hs surface k
  refine ⟨n,?_,eq⟩
  have limit : ¬ P.short fs k := by
    intro small
    apply bad
    apply P.short_wins surface _ cross
    rcases mem with rfl|rfl
    · exact .inl small
    · exact .inr small
  unfold Setup.short at limit
  omega

end Xinghan.Joint
