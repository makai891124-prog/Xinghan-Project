import LibraryFactors

/-! Apply the capacity equivalences to triangular and square dynamics, including
the order-two common divisor for odd square reuse. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}

open Eighth

variable {T X Y : Op} {S : Set ℕ} {l h n : ℕ}

theorem unit_factor (h : Cop X Y) (hy : 0 < count Y) (hyx : count Y ≤ count X)
    (e : Commute X Y) :
    ∃ F : Factors X Y, count F.d = 1 := by
  exact ⟨⟨1,X,Y,by rw [count_unit]; decide,hy,hyx,Commute.one_left _,Commute.one_left _,
    e,h,(one_mul _).symm,(one_mul _).symm⟩,count_unit⟩

theorem plus_plus (T : Op) (m : ℤ) : Commute (plus T 1) (plus T m) := by
  apply AddMonoidHom.ext
  intro x
  change (1:ℤ) • (m • x + T x) + T (m • x + T x) =
    m • ((1:ℤ) • x + T x) + T ((1:ℤ) • x + T x)
  rw [one_zsmul,one_zsmul,map_add,map_zsmul,smul_add,map_add]
  abel

theorem plus_minus (T : Op) (m : ℤ) : Commute (plus T 1) (minus T m) := by
  apply AddMonoidHom.ext
  intro x
  change (1:ℤ) • (m • x - T x) + T (m • x - T x) =
    m • ((1:ℤ) • x + T x) - T ((1:ℤ) • x + T x)
  rw [one_zsmul,one_zsmul,map_sub,map_zsmul,smul_add,map_add]
  abel

theorem odd_range (ht : T^2 = -1) {m : ℤ} (hm : Odd m) :
    common T m = (plus T 1).range := by
  obtain ⟨k,hk⟩ := hm
  rw [common_period T (square_surj ht) m 1 k (by linarith)]
  apply sup_eq_left.mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨-T x,?_⟩
  change (1:ℤ) • (-T x) + T (-T x) = (1:ℤ) • x - T x
  have hs : T (T x) = -x := by change (T^2 : Op) x = -x; rw [ht]; rfl
  rw [one_zsmul,one_zsmul,map_neg,hs]
  abel

def parity (m : ℤ) : ℕ := if Even m then 1 else 2

theorem square_factor (ht : T^2 = -1) (m : ℤ) :
    ∃ F : Factors (plus T m) (minus T m), count F.d = parity m := by
  have hp := forced_count ht m
  have hy : 0 < count (minus T m) := by rw [hp.2]; omega
  have hyx : count (minus T m) ≤ count (plus T m) := by rw [hp.1,hp.2]
  have e : Commute (plus T m) (minus T m) := (opposite_rev T m).symm
  by_cases hm : Even m
  · rw [parity,ite_eq_left hm]
    exact unit_factor (common_even T (square_surj ht) m hm) hy hyx e
  · have hodd : Odd m := (Int.even_or_odd m).resolve_left hm
    have hd : count (plus T 1) = 2 := by rw [(forced_count ht 1).1]; decide
    obtain ⟨F,hF⟩ := split_factors (by rw [hd]; decide : 0 < count (plus T 1))
      (odd_range ht hodd) hy hyx (plus_plus T m) (plus_minus T m) e
    exact ⟨F,by rw [hF,hd,parity,ite_eq_right hm]⟩

theorem hex_counts (m : ℕ) :
    count (plus hex (m:ℤ)) = m^2 + 1 + m ∧
    count (minus hex (m:ℤ)) = m^2 + 1 - m ∧ 0 < m^2 + 1 - m := by
  have e : m < m^2 + 1 := by nlinarith [Nat.zero_le ((m-1)^2)]
  have h : 0 < (m:ℤ)^2 + 1 - m := by nlinarith [sq_nonneg (2*(m:ℤ)-1)]
  refine ⟨?_,?_,by omega⟩
  · apply Int.ofNat_inj.mp
    rw [count_exact,det_plus,show tr hex = 1 by decide,show det hex = 1 by decide,
      mul_one,abs_of_nonneg (by positivity)]
    push_cast
    ring
  · apply Int.ofNat_inj.mp
    rw [count_exact,det_minus,show tr hex = 1 by decide,show det hex = 1 by decide,
      mul_one,abs_of_nonneg (by linarith),Int.ofNat_sub e.le]
    push_cast
    ring

theorem triangle_factor (m : ℕ) :
    ∃ F : Factors (plus hex (m:ℤ)) (minus hex (m:ℤ)), count F.d = 1 := by
  obtain ⟨ha,hb,hp⟩ := hex_counts m
  exact unit_factor (common_hex m) (by rw [hb]; exact hp) (by rw [ha,hb]; omega)
    (opposite_rev hex m).symm

theorem square_capacities (ht : T^2 = -1) (m : ℤ) (hl : IsLeast S l)
    (hh : IsGreatest S h) (hn : h ≤ n) (K : ℕ) :
    (Early (plus T m) (minus T m) n S K ↔
      (m.natAbs^2+1)^(n+(h-l)) ≤ K * parity m ^ (h-l)) ∧
    (Late (plus T m) (minus T m) n S K ↔ (m.natAbs^2+1)^n ≤ K) := by
  obtain ⟨F,hF⟩ := square_factor ht m
  have hp := forced_count ht m
  have lh := hh.2 hl.1
  rw [early_product F hl hh hn K,late_capacity F hh hn K,hF,hp.1,hp.2,← pow_add,
    ← pow_add,Nat.add_sub_of_le hn,show h + (n-l) = n+(h-l) by omega]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem triangle_capacities (m : ℕ) (hl : IsLeast S l)
    (hh : IsGreatest S h) (hn : h ≤ n) (K : ℕ) :
    (Early (plus hex m) (minus hex m) n S K ↔
      (m^2+1+m)^h * (m^2+1-m)^(n-l) ≤ K) ∧
    (Late (plus hex m) (minus hex m) n S K ↔
      (m^2+1+m)^h * (m^2+1-m)^(n-h) ≤ K) := by
  obtain ⟨F,hF⟩ := triangle_factor m
  obtain ⟨ha,hb,_⟩ := hex_counts m
  rw [early_product F hl hh hn K,late_capacity F hh hn K,hF,ha,hb,one_pow,mul_one]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Ninth.Library
