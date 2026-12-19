import SplitGate
namespace Xinghan.BoundaryRows
open Finset Mixed Voltage Parity

/-- One core T observed just above the visibility boundary. Below it each
row exposes one more axis with no affordable cross-interaction with T. -/
structure Sample (N j : ℕ) where
  T : Pattern
  Z : Finset ℕ
  Y : Finset ℕ
  W : Finset ℕ
  axis : ℕ → Pattern
  tag : ℕ → ℕ
  live : Z ∪ Y ∪ W ⊆ activeRows N j
  dz : Disjoint Z Y
  dw : Disjoint (Z ∪ Y) W
  top : ∀ p ∈ Z, lab N p = T
  low : ∀ p ∈ Y, lab N p = T ∪ axis p
  split : ∀ p ∈ Y, apart N T (axis p)
  extra : ∀ p ∈ W, tag p ∈ Y ∧ lab N p = axis (tag p)

variable {N j : ℕ} {w : ℕ →₀ ℚ}

def charge (D : Sample N j) (a b : ℚ) (p : ℕ) : ℚ :=
  if p ∈ D.Z then a else if p ∈ D.Y then -1 else b

theorem budget (D : Sample N j) (hw : allowed N w)
    (a b : ℚ) (za : D.Z.card * a = (D.Y.card:ℚ))
    (wb : ∀ p ∈ D.Y, ((D.W.filter (fun t => D.tag t = p)).card:ℚ) * b = 1) :
    (D.Y.card:ℚ)^2 ≤ (D.Z.card*a^2 + D.Y.card + D.W.card*b^2) *
      energy N (activeRows N j) w := by
  let R := D.Z ∪ D.Y ∪ D.W
  let f := fun p => readout w (lab N p)
  let c := charge D a b
  have cz {p} (hp : p ∈ D.Z) : c p = a := ite_eq_left hp
  have cy {p} (hp : p ∈ D.Y) : c p = -1 := by
    simp [c,charge,hp,show p ∉ D.Z from fun h => disjoint_left.mp D.dz h hp]
  have cw {p} (hp : p ∈ D.W) : c p = b := by
    have k := fun h => disjoint_left.mp D.dw h hp
    simp [c,charge,show p ∉ D.Z from fun h => k (mem_union_left _ h),
      show p ∉ D.Y from fun h => k (mem_union_right _ h)]
  have norm : (∑ p ∈ R, (c p)^2) = D.Z.card*a^2+D.Y.card+D.W.card*b^2 := by
    rw [sum_union D.dw,sum_union D.dz]
    rw [sum_congr rfl (show ∀ p ∈ D.Z, (c p)^2 = a^2 from fun _ h => by rw [cz h]),
      sum_congr rfl (show ∀ p ∈ D.Y, (c p)^2 = 1 from fun _ h => by rw [cy h];norm_num),
      sum_congr rfl (show ∀ p ∈ D.W, (c p)^2 = b^2 from fun _ h => by rw [cw h])]
    simp
  have zs : (∑ p ∈ D.Z, c p * f p) = D.Y.card * readout w D.T := by
    rw [sum_congr rfl (show ∀ p ∈ D.Z, c p * f p = a * readout w D.T from
      fun p h => by simp [f,cz h,D.top p h]),sum_const,nsmul_eq_mul,← mul_assoc,za]
  have ws : (∑ p ∈ D.W, c p * f p) = ∑ p ∈ D.Y, readout w (D.axis p) := by
    rw [← sum_fiberwise_of_maps_to (fun p h => (D.extra p h).1) (fun p => c p * f p)]
    refine sum_congr rfl fun p hp => ?_
    have v (t) (ht : t ∈ D.W.filter (fun t => D.tag t = p)) :
        c t * f t = b * readout w (D.axis p) := by
      obtain ⟨s,k⟩ := mem_filter.mp ht
      simp [cw s,f,(D.extra t s).2,k]
    rw [sum_congr rfl v,sum_const,nsmul_eq_mul,← mul_assoc,wb p hp,one_mul]
  have mass : (∑ p ∈ R, c p * f p) = (D.Y.card:ℚ) := by
    rw [sum_union D.dw,sum_union D.dz,zs,ws]
    have mid : (∑ p ∈ D.Y, c p*f p) =
        ∑ p ∈ D.Y, (1-readout w D.T-readout w (D.axis p)) := by
      refine sum_congr rfl fun p h => ?_
      simp only [cy h,f,D.low p h,split_eval hw (D.split p h)]
      ring
    rw [mid,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  have q := sum_mul_sq_le_sq_mul_sq R c f
  rw [norm,mass] at q
  apply le_trans q
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have sr : (∑ p ∈ R, (f p)^2) = energy N R w := by
    refine sum_congr rfl fun p hp => ?_
    change (readout w (lab N p))^2 = (residual N w p)^2
    rw [raw_value (D.live hp) hw]
  rw [sr]
  exact sum_le_sum_of_subset_of_nonneg D.live (fun _ _ _ => sq_nonneg _)

theorem small (D : Sample N j) (hw : allowed N w) (z : D.Z.card = 6)
    (y : D.Y.card = 6) (k : D.W.card = 6)
    (h : ∀ p ∈ D.Y, (D.W.filter (fun t => D.tag t = p)).card = 1) :
    2 ≤ energy N (activeRows N j) w := by
  have b := budget D hw 1 1 (by simp [z,y]) (fun p hp => by simp [h p hp])
  norm_num [z,y,k] at b
  linarith

theorem large (D : Sample N j) (hw : allowed N w) (z : D.Z.card = 33)
    (y : D.Y.card = 22) (k : D.W.card = 66)
    (h : ∀ p ∈ D.Y, (D.W.filter (fun t => D.tag t = p)).card = 3) :
    11 ≤ energy N (activeRows N j) w := by
  have b := budget D hw (2/3) (1/3) (by norm_num [z,y]) (fun p hp => by norm_num [h p hp])
  norm_num [z,y,k] at b
  linarith

def crosses (N j : ℕ) : Prop :=
  ∃ D : Sample N j, D.Z.card = 6 ∧ D.Y.card = 6 ∧ D.W.card = 6 ∧
    ∀ p ∈ D.Y, (D.W.filter (fun t => D.tag t = p)).card = 1

theorem window (K : ℕ) (h : ∀ n : ℕ, K ≤ n → 4 ∣ n → LocalGRH n →
    crosses n 3) : ¬Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := g 3 le_rfl K
  obtain ⟨D,z,y,b,v⟩ := h _ hk h4 hg
  apply (obstruction_iff (2*m) 3 (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr fun w hw => small D hw z y b v
end Xinghan.BoundaryRows
