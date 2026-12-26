import SharedHub

/-!
# 四边绕量的两个差

同侧的两角都在时刻 3 或 4 读到 D。它们在时刻 3 的读数之差给出方向，
另一对角在时刻 4 的实际根分量命中之差给出有向幅度。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Ten (stamp Sparse Avoid Stamp winding middle)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {σ : Bits G v x l c} {i : K G v x l c}

noncomputable def Setup.atThree (P : Setup G v x l f c) (σ : Bits G v x l c)
    (u : V) : Int := if stamp (P.history σ u) 3 then 1 else 0

noncomputable def Setup.hitFour (P : Setup G v x l f c) (σ : Bits G v x l c)
    (u : V) : Int := if runHit G v x f (P.start σ) 4 u then 1 else 0

theorem middle_cases {U : Stamp} (hu : Sparse U) (au : Avoid U)
    (u0 : U 0) (u7 : U 7) (on : U 3 ∨ U 4) : middle U 3 ∨ middle U 4 := by
  apply (Ten.same_side_form hu au u0 u7).resolve_left
  intro h
  rw [h,h] at on
  exact (by decide : ¬ ((((3 : Ten.Time) = 0 ∨ 3 = (7 : Ten.Time)) ∨
    ((4 : Ten.Time) = 0 ∨ 4 = (7 : Ten.Time))))) on

theorem Setup.middle_span (P : Setup G v x l f c) (h : P.live σ)
    {a b d : V} (ab : P.collar i a b) (bd : P.collar i b d)
    (am : middle (stamp (P.history σ a)) 3) (dm : middle (stamp (P.history σ d)) 4) :
    P.weight σ a b + P.weight σ b d = 5 * P.hitFour σ b - 3 := by
  have uv := P.collar_pair h ab
  have vw := P.collar_pair h bd
  have off3 := uv.1 3 ((am 3).mpr (.inr (.inl rfl)))
  have off4 := (Ten.reverse_pair vw).1 4 ((dm 4).mpr (.inr (.inl rfl)))
  have g := (P.corner_hit h bd off3 off4).2
  have eq := Ten.middle_diff am dm (P.collar_clock h bd).sparse (P.collar_avoid h bd) uv vw
  unfold Setup.weight Setup.hitFour
  rw [eq]
  by_cases act : runHit G v x f (P.start σ) 4 b
  · rw [ite_eq_left act,ite_eq_left (g.mp act)]
    rfl
  · rw [ite_eq_right act,ite_eq_right (mt g.mpr act)]
    rfl

theorem Setup.linear_split (P : Setup G v x l f c) (h : P.live σ)
    {a b d e : V} (ab : P.collar i a b) (bd : P.collar i b d)
    (de : P.collar i d e) (ea : P.collar i e a)
    (am : middle (stamp (P.history σ a)) 3) (dm : middle (stamp (P.history σ d)) 4) :
    P.weight σ a b + P.weight σ b d + P.weight σ d e + P.weight σ e a =
      5 * (P.hitFour σ b - P.hitFour σ e) := by
  have pos := P.middle_span h ab bd am dm
  have neg := P.middle_span h (P.collar_symm ea) (P.collar_symm de) am dm
  rw [P.weight_skew σ d e,P.weight_skew σ e a]
  omega

theorem middle_eq {U W : Stamp} {m : Ten.Time} (a : middle U m) (d : middle W m) :
    U = W := funext fun j => propext ((a j).trans (d j).symm)

theorem Setup.diagonal_zero (P : Setup G v x l f c) {a d : V} (b e : V) (σ : Bits G v x l c)
    (eq : stamp (P.history σ a) = stamp (P.history σ d)) :
    P.weight σ a b + P.weight σ b d + P.weight σ d e + P.weight σ e a =
      5 * (P.atThree σ a - P.atThree σ d) * (P.hitFour σ b - P.hitFour σ e) := by
  rw [P.weight_skew σ b d,P.weight_skew σ e a]
  unfold Setup.weight Setup.atThree
  rw [eq,Int.sub_self,Int.mul_zero,Int.zero_mul]
  omega

theorem Setup.atThree_on (P : Setup G v x l f c) {a : V}
    (am : middle (stamp (P.history σ a)) 3) : P.atThree σ a = 1 :=
  ite_eq_left ((am 3).mpr (.inr (.inl rfl)))

theorem Setup.atThree_off (P : Setup G v x l f c) {a : V}
    (am : middle (stamp (P.history σ a)) 4) : P.atThree σ a = 0 :=
  ite_eq_right (fun h => (by decide : ¬ ((3 : Ten.Time) = 0 ∨ 3 = (4 : Ten.Time) ∨
    3 = (7 : Ten.Time))) ((am 3).mp h))

theorem Setup.linear_ring (P : Setup G v x l f c) (h : P.live σ)
    {a b d e : V} (ab : P.collar i a b) (bd : P.collar i b d)
    (de : P.collar i d e) (ea : P.collar i e a)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7)
    (ma : stamp (P.history σ a) 3 ∨ stamp (P.history σ a) 4)
    (md : stamp (P.history σ d) 3 ∨ stamp (P.history σ d) 4) :
    P.weight σ a b + P.weight σ b d + P.weight σ d e + P.weight σ e a =
      5 * (P.atThree σ a - P.atThree σ d) * (P.hitFour σ b - P.hitFour σ e) := by
  obtain ⟨d₀,d₇⟩ := Ten.same_side_other (P.collar_pair h ab) (P.collar_pair h bd)
    (P.collar_avoid h bd) (P.collar_avoid h de) a₀ a₇
  have ac := middle_cases (P.collar_clock h ab).sparse (P.collar_avoid h ab) a₀ a₇ ma
  have dc := middle_cases (P.collar_clock h de).sparse (P.collar_avoid h de) d₀ d₇ md
  rcases ac with m|m <;> rcases dc with n|n
  · exact P.diagonal_zero b e σ (middle_eq m n)
  · rw [P.atThree_on m,P.atThree_off n]
    exact P.linear_split h ab bd de ea m n
  · rw [P.atThree_off m,P.atThree_on n]
    have g := P.linear_split h de ea ab bd n m
    rw [show (5 : Int) * (0 - 1) = -5 by decide]
    omega
  · exact P.diagonal_zero b e σ (middle_eq m n)

end Xinghan.Joint
