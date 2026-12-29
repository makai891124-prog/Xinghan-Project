import SeamGate

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

/-! All dots are on internal edges. Each strip spends dots on the old
ports u,v and the new middle edge w. The new outer edges are bare. -/

lemma vertex_product {a u : D} (h : p.c a + p.c u ≠ 0) :
    p.c a * (p.c u * (p.c a + p.c u)) = 1 := by
  have he : a ≠ u := by rintro rfl; exact h (p.twice _)
  rw [← p.unequal_one he,unequal]
  ring

lemma carry {a u : D} (h : p.c a + p.c u ≠ 0) (r : ℕ) :
    p.c a ^ r = (p.c u * (p.c a + p.c u)) ^ (2*r) := by
  have he : p.c u * (p.c a + p.c u) = p.c a ^ 2 := by
    apply mul_left_cancel₀ (p.nz a)
    rw [p.vertex_product h,← pow_succ',p.cube]
  have hh : (p.c a ^ 2)^2 = p.c a := by
    rw [← pow_mul,show (2:ℕ)*2 = 3+1 from rfl,pow_succ,p.cube,one_mul]
  rw [he,pow_mul,hh]

lemma power_reduce (a : D) (r : ℕ) : p.c a ^ (r % 3) = p.c a ^ r := by
  conv => rhs; rw [← Nat.mod_add_div r 3]
  rw [pow_add,pow_mul,p.cube,one_pow,mul_one]

def inside (t l r : ℕ) (u v : D) (w : K) :=
  p.c u ^ ((t + 2*l) % 3) * p.c v ^ ((2*r) % 3) * w ^ ((2*l+2*r) % 3)

lemma inside_eq (t l r : ℕ) {a b u v : D} (h : p.wires a b u v) :
    p.inside t l r u v (p.c a + p.c u) = p.c a ^ l * p.c b ^ r * p.c u ^ t := by
  have hb : p.c b + p.c v ≠ 0 := h.1 ▸ h.2
  obtain ⟨i,hi⟩ := p.onto _ h.2
  rw [inside,p.carry h.2 l,p.carry hb r,h.1.symm,← hi,
      p.power_reduce,p.power_reduce,p.power_reduce,pow_add,pow_add,mul_pow,mul_pow]
  ring

def strip (t l r : ℕ) (f : D → D → K) (a b : D) : K :=
  p.rung (fun u v => p.inside t l r u v (p.c a + p.c u) * f u v) a b

lemma strip_eq (t l r : ℕ) (f : D → D → K) (a b : D) :
    p.strip t l r f a b = p.rung (fun u v => p.c u ^ t * f u v) a b *
      (p.c a ^ l * p.c b ^ r) := by
  apply p.factor_rung
  intro u v hw
  rw [p.inside_eq t l r hw]
  ring

lemma strip_plain (l r : ℕ) (f : D → D → K) (a b : D) :
    p.strip 0 l r f a b = p.rung f a b * (p.c a ^ l * p.c b ^ r) := by
  simp only [p.strip_eq,pow_zero,one_mul]

lemma strip_dotted (r : ℕ) (f : D → D → K) (a b : D) :
    p.strip 1 2 r f a b = p.dotted f a b * p.c b ^ r := by
  simp only [p.strip_eq,pow_one,dotted]
  ring

/-- A planar split followed by rungs on positions 23, 12, 23, 12. -/
def widen (i j k : D) (f : D → D → K) (a b c : D) :=
  p.strip 0 (2+i.val) (2+j.val) (fun e h =>
    p.strip 1 2 (2+k.val) (fun s t =>
      p.strip 1 2 0 (fun w z =>
        p.rung (fun y q => p.splitIn f w y q) z t) e s) h c) a b

lemma widen_eq (i j k : D) (f : D → D → K) (a b c : D) :
    p.widen i j k f a b c =
      p.pass4 f a b c * p.c c ^ (2+k.val) * (p.c a ^ (2+i.val) * p.c b ^ (2+j.val)) := by
  simp only [widen,p.strip_plain,p.strip_dotted,pow_zero,mul_one,pass1,pass2,pass3,pass4]
  congr 1
  exact p.factor_rung _ (fun _ _ _ => rfl)

theorem universal_gate (i j k : D) (g : K → K) (a b c : D) :
    p.widen i j k (p.byCharge g) a b c =
      p.c a ^ i.val * p.c b ^ j.val * p.c c ^ k.val * g (p.total a b c) := by
  rw [p.widen_eq,p.pass4_charge]
  simp only [pow_add]
  calc
    _ = p.c a ^ 3 * p.c b ^ 3 * p.c c ^ 3 *
        (p.c a ^ i.val * p.c b ^ j.val * p.c c ^ k.val * g (p.total a b c)) := by ring
    _ = _ := by rw [p.cube,p.cube,p.cube,one_mul,one_mul,one_mul]

end Palette
end Xinghan.Boundary
