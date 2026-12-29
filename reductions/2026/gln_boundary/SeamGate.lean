import SeamLadder

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

/-!
  From two ports to three. A split makes the first two outputs distinct.
  Each rung joins adjacent strands only. Every factor that depends just
  on total additive charge passes through the whole construction.
-/

open Classical

def splitIn (f : D → D → K) (a b c : D) : K :=
  ∑ u, if p.c a + p.c b = p.c u then f u c else 0

def pass1 (f : D → D → K) (a b c : D) :=
  p.rung (fun u v => p.splitIn f a u v) b c

def pass2 (f : D → D → K) (a b c : D) :=
  p.dotted (fun u v => p.pass1 f u v c) a b

def pass3 (f : D → D → K) (a b c : D) :=
  p.dotted (fun u v => p.pass2 f a u v) b c

def pass4 (f : D → D → K) (a b c : D) :=
  p.rung (fun u v => p.pass3 f u v c) a b

def byCharge (g : K → K) (u v : D) := g (p.c u + p.c v)
def total (a b c : D) := p.c a + p.c b + p.c c

lemma factor_rung {f g : D → D → K} {a b : D} (t : K)
    (h : ∀ u v, p.wires a b u v → f u v = g u v * t) :
    p.rung f a b = p.rung g a b * t := by
  simp only [rung, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hw : p.wires a b u v
  · rw [ite_eq_left hw,ite_eq_left hw,h u v hw]
  · rw [ite_eq_right hw,ite_eq_right hw,zero_mul]

lemma factor_dotted {f g : D → D → K} {a b : D} (t : K)
    (h : ∀ u v, p.wires a b u v → f u v = g u v * t) :
    p.dotted f a b = p.dotted g a b * t := by
  rw [dotted,dotted,mul_assoc]
  exact congrArg _ (p.factor_rung _ (fun u v hw => by rw [h u v hw,mul_assoc]))

lemma split_charge (g : K → K) (a b c : D) :
    p.splitIn (p.byCharge g) a b c = p.unequal a b * g (p.total a b c) := by
  by_cases ha : a = b
  · subst b
    have hz (u : D) : (0 : K) ≠ p.c u := Ne.symm (p.nz _)
    simp [splitIn,p.twice,hz]
  obtain ⟨u,hu⟩ := p.onto (p.c a + p.c b) (by
    rw [ne_eq,p.add_zero_iff]; exact fun h => ha (p.injective h))
  rw [splitIn,p.unequal_one ha,one_mul,Fintype.sum_eq_single u]
  · rw [ite_eq_left hu.symm,byCharge,hu,total]
  · intro i hi
    exact ite_eq_right (fun h => hi (p.injective (h.symm.trans hu.symm)))

lemma pass1_charge (g : K → K) (a b c : D) :
    p.pass1 (p.byCharge g) a b c = p.unequal a c * g (p.total a b c) := by
  rw [pass1,← p.swap1 a b c]
  apply p.factor_rung
  intro u v hw
  rw [p.split_charge,total,total,add_assoc,add_assoc (p.c a) (p.c b),p.wire_charge hw]

lemma pass2_charge (g : K → K) (a b c : D) :
    p.pass2 (p.byCharge g) a b c = p.second a b c * g (p.total a b c) := by
  rw [pass2,← p.swap2]
  apply p.factor_dotted
  intro u v hw
  rw [p.pass1_charge,total,total,p.wire_charge hw]

lemma pass3_charge (g : K → K) (a b c : D) :
    p.pass3 (p.byCharge g) a b c = p.third a b c * g (p.total a b c) := by
  rw [pass3,← p.swap3]
  apply p.factor_dotted
  intro u v hw
  rw [p.pass2_charge,total,total,add_assoc,add_assoc (p.c a) (p.c b),p.wire_charge hw]

theorem pass4_charge (g : K → K) (a b c : D) :
    p.pass4 (p.byCharge g) a b c = p.c a * p.c b * p.c c * g (p.total a b c) := by
  rw [pass4,← p.swap4]
  apply p.factor_rung
  intro u v hw
  rw [p.pass3_charge,total,total,p.wire_charge hw]

end Palette
end Xinghan.Boundary
