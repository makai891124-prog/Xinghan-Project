import SeamGraph

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical

/-! Five trivalent vertices on a ring, evaluated by two two-vertex rungs
    and a last vertex. The simplification uses no list of boundary words. -/

def eqBit (K : Type) [Field K] (a b : D) : K := if a=b then 1 else 0

def triple (a b c : D) : K := if p.c a + p.c b + p.c c = 0 then 1 else 0

def balanced5 (a b c d e : D) : Prop :=
  p.c a + p.c b + p.c c + p.c d + p.c e = 0

def pentagon (a b c d e : D) : K :=
  p.rung (fun i j => ∑ k, if p.wires c d j k then p.triple i k e else 0) a b

lemma half_rung (c d j : D) (f : D → K) :
    (∑ k, if p.wires c d j k then f k else 0) =
      eqBit K c d * f j + eqBit K j d * f c := by
  by_cases h : c = d
  · subst d
    by_cases h' : j = c
    · simp [h',p.wires_iff,eqBit,p.twice]
    · simp [p.wires_iff,eqBit,h']
  · by_cases h' : j = d <;> simp [h',p.wires_iff,eqBit,h]

lemma rung_formula (a b : D) (f : D → D → K) :
    p.rung f a b = f b a + eqBit K a b * ∑ i, f i i := by
  by_cases h : a = b
  · subst b
    simp [p.rung_eq,eqBit]
  · simp [p.rung_ne f h,eqBit,h]

theorem pentagon_formula (a b c d e : D) :
    p.pentagon a b c d e =
      eqBit K a b * p.triple d c e +
      eqBit K c d * p.triple b a e + eqBit K a d * p.triple b c e := by
  rw [pentagon,p.rung_formula]
  have h : (∑ i, ∑ k, if p.wires c d i k then p.triple i k e else 0) =
      p.triple d c e := by
    change p.rung (fun i k => p.triple i k e) c d = _
    rw [p.rung_formula]
    simp [triple,p.twice,p.nz]
  rw [h,p.half_rung]
  ring

lemma bit_triple (a b c d e : D) :
    eqBit K a b * p.triple c d e =
      if p.balanced5 a b c d e then eqBit K a b else 0 := by
  by_cases he : a = b
  · simp [he,eqBit,triple,balanced5,p.twice]
  · simp [he,eqBit]

theorem pentagon_mask (a b c d e : D) :
    p.pentagon a b c d e = if p.balanced5 a b c d e then
      eqBit K a b + eqBit K c d + eqBit K a d else 0 := by
  have h1 : p.balanced5 a b d c e ↔ p.balanced5 a b c d e := by
    unfold balanced5; rw [add_right_comm (p.c a + _)]
  have h2 : p.balanced5 c d b a e ↔ p.balanced5 a b c d e := by
    unfold balanced5; rw [show p.c c + p.c d + p.c b + p.c a = p.c a + p.c b + p.c c + p.c d by ac_rfl]
  have h3 : p.balanced5 a d b c e ↔ p.balanced5 a b c d e := by
    unfold balanced5; rw [show p.c a + p.c d + p.c b + p.c c = p.c a + p.c b + p.c c + p.c d by ac_rfl]
  simp only [p.pentagon_formula,p.bit_triple,h1,h2,h3]
  split <;> simp

end Palette
end Xinghan.Boundary
