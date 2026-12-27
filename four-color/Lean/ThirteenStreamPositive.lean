import ThirteenStreamRemove

/-! 非零总和一定能在某一对物理端点的净次数上读到，正负方向也保留。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

theorem nonpos (sk : skew W) (h : ∀ i j, 0 < flow E i j → W i j ≤ 0) :
    total E W ≤ 0 := by
  suffices aux : ∀ n, E.length = n → total E W ≤ 0 from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing E with
  | ind n ih =>
    intro size
    cases E with
    | nil => exact Int.le_refl _
    | cons e D =>
      obtain ⟨a,b⟩ := e
      let L := (a,b) :: D
      have len : (except L a b).length < n := by
        have s : except L a b = except D a b := by simp [L,except,separate]
        rw [s,←size]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      have rest : total (except L a b) W ≤ 0 := by
        apply ih _ len _ rfl
        intro i j p
        have r := (except_support (Int.ne_of_gt p)).2
        rw [r] at p
        exact h _ _ p
      have q : flow L a b * W a b ≤ 0 := by
        by_cases p : 0 < flow L a b
        · exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) (h _ _ p)
        by_cases r : 0 < flow L b a
        · have t := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt r) (h b a r)
          rw [flow_skew L a b,sk a b,Int.neg_mul_neg]
          exact t
        have t := flow_skew L a b
        rw [show flow L a b = 0 by omega,Int.zero_mul]
        exact Int.le_refl _
      change total L W ≤ 0
      rw [drop_pair sk L a b]
      exact Int.add_nonpos rest q

theorem pick (sk : skew W) (pos : 0 < total E W) :
    ∃ i j, 0 < flow E i j ∧ 0 < W i j := by
  apply Classical.byContradiction
  intro h
  apply Int.not_le_of_gt pos
  exact nonpos sk fun i j t => Int.le_of_not_gt fun k => h ⟨i,j,t,k⟩

theorem on_net (sk : skew W) (st : skew T)
    (eq : ∀ i j, flow E i j ≠ 0 → W i j = T i j) : total E W = total E T := by
  have bound {a b : V → V → Int} (u : skew a) (v : skew b)
      (n : ∀ i j, flow E i j ≠ 0 → a i j = b i j) : total E a ≤ total E b := by
    have r : skew (fun i j => a i j - b i j) := by
      intro i j
      change a i j - b i j = -(a j i - b j i)
      rw [u i j, v i j]
      omega
    have h := nonpos (E := E) r fun i j t => by rw [n i j (Int.ne_of_gt t)]; omega
    rw [total_sub] at h
    omega
  exact Int.le_antisymm (bound sk st eq) (bound st sk fun i j h => (eq i j h).symm)

end Xinghan.Joint.Stream
