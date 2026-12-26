import SixLimit

/-!
# 每个分量的净绕数都是偶数

三份受阻记录使交叉积落在 100 的倍数中。若只知道两份受阻，
只需展示一个差分被十整除，即已排除 −25。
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

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

/-- 只需要一个差分的两行有意义。 -/
theorem Setup.exclude_minus25 (P : Setup G v x l f c) (hs : P.live σ)
    (other : P.live (toggleAt i σ) ∨ P.live (toggleAt j σ))
    (surface : Surface (cut G v).edge x fs) : P.crossNet fs σ i j ≠ -25 := by
  have div : 10 ∣ P.crossNet fs σ i j := by
    apply P.cross_ten
    rcases other with hi|hj
    · exact .inr ⟨P.net_ten hs surface j,P.net_ten hi surface j⟩
    · exact .inl ⟨P.net_ten hs surface i,P.net_ten hj surface i⟩
  omega

theorem Setup.cross_hundred (P : Setup G v x l f c) (hs : P.live σ)
    (hi : P.live (toggleAt i σ)) (hj : P.live (toggleAt j σ))
    (surface : Surface (cut G v).edge x fs) : 100 ∣ P.crossNet fs σ i j :=
  Int.mul_dvd_mul (Int.dvd_sub (P.net_ten hi surface j) (P.net_ten hs surface j))
    (Int.dvd_sub (P.net_ten hj surface i) (P.net_ten hs surface i))

theorem Setup.minus25_exits (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (cross : P.crossNet fs σ i j = -25) :
    P.exitAt σ ∨ (P.exitAt (toggleAt i σ) ∧ P.exitAt (toggleAt j σ)) := by
  by_cases hs : P.live σ
  · exact .inr ⟨P.exit_of_dead (fun hi => P.exclude_minus25 hs (.inl hi) surface cross),
      P.exit_of_dead (fun hj => P.exclude_minus25 hs (.inr hj) surface cross)⟩
  · exact .inl (P.exit_of_dead hs)

theorem Setup.cross_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (cross : ¬ 100 ∣ P.crossNet fs σ i j) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  have all (s) : P.live s := byContradiction fun n => bad (P.wins (P.exit_of_dead n))
  exact cross (P.cross_hundred (all σ) (all _) (all _) surface)

/-- 中间的整除先逐项建立，再从总量十取出一个奇数项。 -/
theorem Setup.half_sum (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) :
    (P.bc.map (fun i => P.net fs σ i / 10)).sum = 1 := by
  have same : P.bc.map (fun i => 10 * (P.net fs σ i / 10)) = P.bc.map (P.net fs σ) := by
    apply List.map_congr_left
    intro k _
    exact Int.mul_ediv_cancel' (P.net_ten hs surface k)
  have h := congrArg List.sum same
  rw [SignCube.sum_scale P.bc (fun i => P.net fs σ i / 10) 10,P.net_sum hs surface] at h
  exact Int.eq_of_mul_eq_mul_left (a := 10) (by decide) (h.trans (Int.mul_one 10).symm)

theorem Setup.odd_net (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) :
    ∃ i ∈ P.bc, ∃ r : Int, P.net fs σ i = 20 * r + 10 := by
  apply byContradiction
  intro no
  have ev (L : List (K G v x l c)) (sub : ∀ k ∈ L, k ∈ P.bc) :
      20 ∣ (L.map (P.net fs σ)).sum := by
    induction L with
    | nil => exact Int.dvd_zero _
    | cons k L ih =>
      rw [List.map_cons,List.sum_cons]
      apply Int.dvd_add _ (ih fun _ m => sub _ (List.mem_cons_of_mem _ m))
      have := P.net_ten hs surface k
      have off : P.net fs σ k ≠ 20 * (P.net fs σ k / 20) + 10 :=
        fun eq => no ⟨k,sub _ (by simp),_,eq⟩
      omega
  have := ev P.bc (fun _ h => h)
  rw [P.net_sum hs surface] at this
  omega

/-- 总绕数二迫使至少一条长表发生翻向，或者原起点的一步邻居存在出口。 -/
theorem Setup.long_or_exit (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    ∃ i ∈ P.bc, P.out σ i ≠ σ i ∧ (∃ r : Int, P.net fs σ i = 20 * r + 10) ∧
      ((∃ n : Nat, 4 ≤ n ∧ (fs.flatMap (P.collarAt i)).length = 2 * n) ∨
        P.exitAt (toggleAt i σ)) := by
  obtain ⟨k,m,r,h⟩ := P.odd_net hs surface
  have nz : P.net fs σ k ≠ 0 := by omega
  refine ⟨k,m,fun he => nz (P.net_zero fs he),⟨r,h⟩,?_⟩
  obtain ⟨n,eq⟩ := P.collar_even hs surface k
  by_cases big : 4 ≤ n
  · exact .inl ⟨n,big,eq⟩
  · exact .inr (P.six_escape hs surface links (by omega) nz)

end Xinghan.Joint
