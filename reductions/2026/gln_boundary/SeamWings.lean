import SeamPanel

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
variable (u v : D → K)

/-! The mirror sends (a,b,c,d,e) to (b,a,e,d,c). No boundary list is used.
    Each term singles out one triple of equal entries on the seam. -/

def wing : Form5 K := fun _ b c d e =>
  if b = c ∧ c = e then (∑ x, u x) * (v d + v e) else 0

lemma cancel_bc {a b d e : D} (h : p.balanced5 a b b d e) :
    a ≠ d ∧ d ≠ e ∧ a ≠ e := by
  apply p.disjoint_pairs (a := b) (b := b) _ rfl
  unfold balanced5 at *
  rw [show p.c b + p.c b + p.c a = p.c a + p.c b + p.c b by ac_rfl]
  exact h

lemma pulse_bc {a b d e : D} (h : p.balanced5 a b b d e) :
    lastPulse u a b b d e * lastPulse v b a e d b =
      wing u v a b b d e + wing v u b a e d b := by
  obtain ⟨had,hde,hae⟩ := p.cancel_bc h
  by_cases hbe : b = e
  · subst b
    have hs : u a + (u d + u e) = ∑ x, u x := by
      have hx := p.sum_five h u
      rw [add_assoc (u a),p.twice,add_zero,add_assoc] at hx
      exact hx
    simp [lastPulse,wing,eqBit,hae,hs]
  · have hb : a = b ∨ d = b := by
      by_contra! he
      have hx := p.bit_odd h b
      simp [eqBit,Ne.symm he.1,Ne.symm he.2,hbe,p.twice] at hx
    rcases hb with hab|hdb
    · subst a
      simp [lastPulse,wing,eqBit,hbe,p.twice]
    · subst d
      simp [lastPulse,wing,eqBit,hae,hbe,p.twice]

lemma pulse_join {a b c d e : D} (h : p.balanced5 a b c d e) :
    lastPulse u a b c d e * lastPulse v b a e d c =
      wing u v a b c d e + wing v u b a e d c := by
  by_cases hbc : b = c
  · subst c
    exact p.pulse_bc u v h
  by_cases hae : a = e
  · subst e
    rw [mul_comm,add_comm]
    exact p.pulse_bc v u ((p.balanced_swap _ _ _ _ _).mp h)
  by_cases hbe : b = e
  · subst e
    have hac : a ≠ c := by
      rintro rfl
      unfold balanced5 at h
      rw [show p.c a + p.c b + p.c a + p.c d + p.c b =
        p.c a + p.c a + (p.c b + p.c b) + p.c d by ac_rfl,
        p.twice,p.twice,zero_add,zero_add] at h
      exact p.nz _ h
    simp [lastPulse,wing,eqBit,hbc,hae,hac]
  · simp [lastPulse,wing,eqBit,hbc,hae,hbe]

def joined : Form5 K := fun a b c d e =>
  p.panel u a b c d e * p.panel v b a e d c

theorem joined_value (a b c d e : D) :
    p.joined u v a b c d e =
      if p.balanced5 a b c d e then
        wing u v a b c d e + wing v u b a e d c else 0 := by
  rw [joined,p.panel_value,p.panel_value,← p.balanced_swap a b c d e]
  split
  next h => exact p.pulse_join u v h
  next => exact zero_mul _

theorem silent_zero_sum (hu : ∑ x, u x = 0) (hv : ∑ x, v x = 0)
    (a b c d e : D) : p.joined u v a b c d e = 0 := by
  simp [p.joined_value,wing,hu,hv]

theorem silent_flat (s t : K) (a b c d e : D) :
    p.joined (fun _ => s) (fun _ => t) a b c d e = 0 := by
  simp [p.joined_value,wing,p.twice]

end Palette
end Xinghan.Boundary
