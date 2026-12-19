import BridgeGate
namespace Xinghan.FrequencyPath
open Parity Mixed
abbrev W := ℕ →₀ ℚ

/-- All occurrences and links are selected before the weight is known. -/
inductive Trace (N j : ℕ) (M : ℚ) : Pattern → ℕ → Prop
  | seen {A : Pattern} (h : M ≤ freq N j A) : Trace N j M A 1
  | direct {A B C D : Pattern} (hb : M ≤ freq N j B)
      (hc : M ≤ freq N j C) (hd : M ≤ freq N j D)
      (idn : ∀ w : W, allowed N w → readout w A = readout w B + readout w C - readout w D) :
        Trace N j M A 3
  | triangle {A B C D F : Pattern} (hb : M ≤ freq N j B)
      (hc : M ≤ freq N j C) (hd : M ≤ freq N j D) (hf : M ≤ freq N j F)
      (idn : ∀ w : W, allowed N w →
        2 * readout w A = readout w B + readout w C - readout w D + readout w F) :
        Trace N j M A 2
  | link {A B C D : Pattern} {n : ℕ} (hb : M ≤ freq N j B)
      (hc : M ≤ freq N j C) (h : Trace N j M D n)
      (idn : ∀ w : W, allowed N w → readout w A = readout w B + readout w C - readout w D) :
        Trace N j M A (n+2)

variable {N j n : ℕ} {M e : ℚ} {A : Pattern} {w : W}
theorem bounded (hw : allowed N w)
    (hq : ∀ D, M ≤ freq N j D → |readout w D| ≤ e)
    (h : Trace N j M A n) : |readout w A| ≤ n*e := by
  induction h with
  | seen d => simpa using hq _ d
  | direct b c d i =>
    rw [abs_le,i w hw]
    norm_num
    constructor <;> linarith [(abs_le.mp (hq _ b)),(abs_le.mp (hq _ c)),(abs_le.mp (hq _ d))]
  | triangle b c d f i =>
    rw [abs_le]
    norm_num
    constructor <;> linarith [i w hw,abs_le.mp (hq _ b), abs_le.mp (hq _ c),
      abs_le.mp (hq _ d),abs_le.mp (hq _ f)]
  | link b c _ i ih =>
    rw [abs_le,i w hw,Nat.cast_add]
    norm_num
    constructor <;> linarith [abs_le.mp (hq _ b),abs_le.mp (hq _ c),abs_le.mp ih]

def ready (N j : ℕ) (M : ℚ) : Prop :=
  ∃ (A B C D F G H : Pattern) (k l : ℕ),
    Trace N j M A k ∧ Trace N j M B l ∧ k+l+5 ≤ 240 ∧
    M ≤ freq N j C ∧ M ≤ freq N j D ∧ M ≤ freq N j F ∧
    M ≤ freq N j G ∧ M ≤ freq N j H ∧
    ∀ w : W, allowed N w →
      1 = readout w C - readout w A - readout w B - readout w D +
        readout w F + readout w G + readout w H

theorem witness (h : ready N j M) (hw : allowed N w) :
    ∃ A, M ≤ freq N j A ∧ (1:ℚ)/240 ≤ |readout w A| := by
  by_contra! hn
  have small (A) (ha : M ≤ freq N j A) := (hn A ha).le
  obtain ⟨A,B,C,D,F,G,H,k,l,a,b,kl,c,d,f,g,h,i⟩ := h
  have k' : (k:ℚ)+l+5 ≤ 240 := by exact_mod_cast kl
  have q := (abs_le.mp (bounded hw small a)).1
  have r := (abs_le.mp (bounded hw small b)).1
  linarith [i w hw,(le_abs_self _).trans_lt (hn C c),(abs_le.mp (small D d)).1,
    (abs_le.mp (small F f)).2,(abs_le.mp (small G g)).2,(abs_le.mp (small H h)).2]

theorem price (hm : 0 ≤ M) (h : ready N j M) (hw : allowed N w) :
    M/57600 ≤ energy N (activeRows N j) w := by
  obtain ⟨A,hA,ha⟩ := witness h hw
  have k := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/240) ha 2
  rw [sq_abs] at k
  have r := mul_le_mul hA k (by positivity) (hm.trans hA)
  linarith [Nine.observed (j:=j) A hw]

theorem window (K : ℕ) (h : ∀ n : ℕ, K ≤ n → 4 ∣ n → LocalGRH n →
    Nine.pairTest n 3 ∨ ready n 3 115200) : ¬Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := g 3 le_rfl K
  apply (obstruction_iff (2*m) 3 (by omega)).mp _ hr
  refine (complete _ _ (by omega)).mpr fun w hw => ?_
  rcases h (2*m) hk h4 hg with h|h
  · exact Nine.three_rows h hw
  have b := price (by norm_num) h hw
  norm_num at b
  exact b
end Xinghan.FrequencyPath
