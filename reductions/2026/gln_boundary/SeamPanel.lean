import SeamPulse

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
variable (u : D → K)

/-! A five-cycle with one marked spoke and four ordinary rungs. -/

def legFirst : Form5 K := fun a b c d e =>
  p.rung (fun i j => u j * p.pentagon i j c d e) a b

def legSecond : Form5 K := fun a b c d e =>
  p.rung (fun i j => p.legFirst u a i j d e) b c

def legThird : Form5 K := fun a b c d e =>
  p.rung (fun i j => p.legSecond u a b i j e) c d

def panel : Form5 K := fun a b c d e =>
  p.rung (fun i j => p.legThird u a b c i j) d e

lemma legFirst_value (a b c d e : D) :
    p.legFirst u a b c d e = if p.balanced5 a b c d e then firstPulse u a b c d e else 0 := by
  have h (i j : D) (hw : p.wires a b i j) :
      p.balanced5 i j c d e ↔ p.balanced5 a b c d e := by
    unfold balanced5
    rw [p.wire_charge hw]
  have hr := p.rung_if a b (fun i j => startPulse u i j c d e)
    (fun i j => p.balanced5 i j c d e) h
  rw [legFirst]
  simp only [p.pentagon_mask,mul_ite,mul_zero]
  change p.rung (fun i j => if p.balanced5 i j c d e then startPulse u i j c d e else 0) a b = _
  refine hr.trans ?_
  split
  next hh => exact p.raw1 u hh
  next => rfl

lemma legSecond_value (a b c d e : D) :
    p.legSecond u a b c d e = if p.balanced5 a b c d e then secondPulse u a b c d e else 0 := by
  have h (i j : D) (hw : p.wires b c i j) :
      p.balanced5 a i j d e ↔ p.balanced5 a b c d e := by
    unfold balanced5
    rw [add_assoc (p.c a) (p.c i),p.wire_charge hw,← add_assoc]
  have hr := p.rung_if b c (fun i j => firstPulse u a i j d e)
    (fun i j => p.balanced5 a i j d e) h
  simp only [legSecond,p.legFirst_value]
  refine hr.trans ?_
  simp only [p.raw2]

lemma legThird_value (a b c d e : D) :
    p.legThird u a b c d e = if p.balanced5 a b c d e then thirdPulse u a b c d e else 0 := by
  have h (i j : D) (hw : p.wires c d i j) :
      p.balanced5 a b i j e ↔ p.balanced5 a b c d e := by
    unfold balanced5
    rw [add_assoc _ (p.c i),p.wire_charge hw,← add_assoc]
  have hr := p.rung_if c d (fun i j => secondPulse u a b i j e)
    (fun i j => p.balanced5 a b i j e) h
  simp only [legThird,p.legSecond_value]
  refine hr.trans ?_
  simp only [p.raw3]

theorem panel_value (a b c d e : D) :
    p.panel u a b c d e = if p.balanced5 a b c d e then lastPulse u a b c d e else 0 := by
  have h (i j : D) (hw : p.wires d e i j) :
      p.balanced5 a b c i j ↔ p.balanced5 a b c d e := by
    unfold balanced5
    rw [add_assoc _ (p.c i),p.wire_charge hw,← add_assoc]
  have hr := p.rung_if d e (fun i j => thirdPulse u a b c i j)
    (fun i j => p.balanced5 a b c i j) h
  simp only [panel,p.legThird_value]
  refine hr.trans ?_
  split
  next hh => exact p.raw4 u hh
  next => rfl

end Palette
end Xinghan.Boundary
