import EdgeWeights
namespace Xinghan.Twelve
open Finset Parity

def top (N p : ℕ) : Prop := (edges N (lab N p)).card = 6
instance (N p : ℕ) : Decidable (top N p) := by unfold top; infer_instance

def capA (e : ℕ) : ℚ := 4/25 + if e=6 then 1/5 else 0
def capB (e : ℕ) : ℚ := 16/81 - if e=6 then 7/81 else 0

theorem price {k e : ℕ} (h : Profile k e) :
    (level k e (2/5) (1/3))^2 ≤ capA e ∧
    (level k e (4/9) (7/27))^2 ≤ capB e ∧
    ((level k e (4/9) (7/27))^2 = capB e →
      e = 0 ∨ level k e (4/9) (7/27) = if e = 6 then 1/3 else -4/9) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,u,h⟩|⟨rfl,u,h⟩
  · norm_num [level,capA,capB]
  all_goals interval_cases e <;> norm_num [level,capA,capB]

variable {N : ℕ} {I : Finset ℕ}

def Forces (N : ℕ) (I : Finset ℕ) : Prop :=
  ∀ w, allowed N w → 2 ≤ energy N I w

theorem corner (hn : 27 < N) (sub : I ⊆ activeRows N 3) (he : ∀ p ∈ I, Even N p)
    (size : I.card ≤ 11) (force : Forces N I) :
    (I.filter (top N)).card = 2 ∧
    (∑ p ∈ I, (signal N p (4/9) (7/27))^2) = 2 ∧
    ∀ p ∈ I, (edges N (lab N p)).Nonempty →
      signal N p (4/9) (7/27) = if top N p then 1/3 else -4/9 := by
  have ha (p : ℕ) (hp : p ∈ I) := price (profile hn (sub hp) (he p hp))
  have pos : 0 < N := by omega
  obtain ⟨w,hw,eq⟩ := plain pos sub (2/5) (1/3)
  have a := (force w hw).trans (eq.le.trans (sum_le_sum (fun p hp => (ha p hp).1)))
  unfold capA at a
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
  change 2 ≤ (I.card:ℚ)*(4/25) + ((I.filter (top N)).card:ℚ)*(1/5) at a
  have hsize : (I.card:ℚ) ≤ 11 := by exact_mod_cast size
  have l : 2 ≤ (I.filter (top N)).card := by
    by_contra! lt
    have z : ((I.filter (top N)).card:ℚ) ≤ 1 := by exact_mod_cast (show (I.filter (top N)).card ≤ 1 by omega)
    linarith
  have lq : 2 ≤ ((I.filter (top N)).card:ℚ) := by exact_mod_cast l
  obtain ⟨u,hu,eu⟩ := plain pos sub (4/9) (7/27)
  have b := (force u hu).trans eu.le
  have up : ∑ p ∈ I, (signal N p (4/9) (7/27))^2 ≤
      ∑ p ∈ I, capB (edges N (lab N p)).card := sum_le_sum (fun p hp => (ha p hp).2.1)
  have eqB : (∑ p ∈ I, capB (edges N (lab N p)).card) =
      (I.card:ℚ)*(16/81) - ((I.filter (top N)).card:ℚ)*(7/81) := by
    unfold capB
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rfl
  have t : ((I.filter (top N)).card:ℚ) = 2 := by linarith
  have both := up.antisymm (by linarith)
  refine ⟨by exact_mod_cast t,by linarith,?_⟩
  intro p hp h
  have e := (sum_eq_sum_iff_of_le (fun p hp => (ha p hp).2.1)).mp both p hp
  exact ((ha p hp).2.2 e).resolve_left (card_pos.mpr h).ne'

theorem stationary (hn : 0 < N) (sub : I ⊆ activeRows N 3)
    (force : Forces N I) (u v : ℚ)
    (eq : ∑ p ∈ I, (signal N p u v)^2 = 2) (B : Pattern) :
    ∑ p ∈ I.filter (fun p => B ∈ edges N (lab N p)), signal N p u v = 0 := by
  let J := I.filter (fun p => B ∈ edges N (lab N p))
  let s := ∑ p ∈ J, signal N p u v
  let c := (J.card:ℚ)
  have C : 0 < c+1 := by dsimp [c]; positivity
  let z := -s/(c+1)
  have zz : z*(c+1) = -s := div_mul_cancel₀ _ C.ne'
  obtain ⟨w,hw,ew⟩ := attain hn sub u v z B
  have h := (force w hw).trans ew.le
  have step (p : ℕ) : (signal N p u v + (if B ∈ edges N (lab N p) then z else 0))^2 =
      (signal N p u v)^2 + if B ∈ edges N (lab N p) then 2*z*signal N p u v + z^2 else 0 := by
    split <;> ring
  simp_rw [step] at h
  rw [sum_add_distrib,eq,← sum_filter,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  change 2 ≤ 2+(2*z*s+c*z^2) at h
  have z0 : z = 0 := by
    by_contra hz
    have h1 := mul_pos (sq_pos_of_ne_zero hz) C
    nlinarith only [h,h1,congrArg (fun t => z*t) zz,sq_nonneg z]
  change s = 0
  rw [z0,zero_mul] at zz
  linarith

end Xinghan.Twelve
