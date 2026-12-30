import RimProbePortStar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

/-- The transposition induced on differences by the cyclic renaming of faces. -/
def portBack (c : Hue) : Hue := (c.1 ^^ c.2,c.2)

def portPick (c : Hue) : Hue := (c.1,c.1 ^^ c.2)

lemma portBack.diff_rule : ∀ a b : Hue, Cuts.diff (backName a) (backName b) =
    portBack (Cuts.diff a b) := by decide

theorem portInner.step (s i : Fin 5) :
    portInner (s+1) i = portBack (if i - s = 0 ∨ i - s = 1
      then portPick (portInner s i) else portInner s i) := by
  simp only [portInner,← sub_sub]
  generalize i-s = j
  match j with
  | 0 | 1 | 2 | 3 | 4 => decide

theorem portOuter.step (s i : Fin 5) :
    portOuter (s+1) i = portBack (if i - s = 4 ∨ i - s = 1
      then portPick (portOuter s i) else portOuter s i) := by
  rw [portOuter.value,portOuter.value,← sub_sub]
  generalize i-s = j
  match j with
  | 0 | 1 | 2 | 3 | 4 => decide

theorem portFace.pulse_step (s i : Fin 5) :
    (portFace s i = q2 ↔ portFace (s+1) i = q1) ∧
    (portFace s i = q3 ↔ portFace (s+1) i = q2) := by
  simp only [portFace,mul_add,mul_one,← sub_sub]
  generalize i-2*s = j
  match j with
  | 0 | 1 | 2 | 3 | 4 => decide

theorem portInner.one (i : Fin 5) : ∀ s, portInner s i = q2 ↔ i=s := by
  intro s
  rw [show i=s ↔ i-s=0 from sub_eq_zero.symm]
  unfold portInner
  generalize i-s = j
  match j with
  | 0 | 1 | 2 | 3 | 4 => decide
end Frontier

end Xinghan.Plane
