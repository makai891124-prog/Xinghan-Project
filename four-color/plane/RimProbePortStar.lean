import RimProbePortDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

/-- The canonical boundary 10203 with start at 2s. -/
def portFace (s i : Fin 5) := lockB (i - 2*s)

def portOuter (s : Fin 5) := starPorts (portLabel (portFace s))

def portInner (s i : Fin 5) := five_vals q2 q3 q1 q3 q1 (i-s)

lemma portFace.access (s : Fin 5) : ringShift (portFace s) (2*s) = lockB := by
  funext i
  simp [portFace,ringShift]

lemma portFace.good (s : Fin 5) : goodWord (portFace s) := by
  have r : portFace s = ringShift lockB (-(2*s)) := by
    funext i
    rw [portFace,ringShift,sub_eq_add_neg,add_comm]
  rw [r]
  exact pentagram.rotate (pentCode.good _) _

theorem portOuter.value (s i : Fin 5) :
    portOuter s i = five_vals q1 q2 q2 q2 q3 (i-s) := by
  simp only [portOuter,portFace,starPorts,portLabel,← mul_sub,
    show 2*i+1-2*s = 2*(i-s)+1 by rw [mul_sub,add_sub_right_comm]]
  generalize i-s = j
  match j with
  | 0 | 1 | 2 | 3 | 4 => rfl

lemma portInner.fills (s : Fin 5) : ringFills (portOuter s) (portInner s) := by
  constructor
  · intro i
    unfold portInner
    generalize i-s = j
    match j with
    | 0 | 1 | 2 | 3 | 4 => decide
  intro i
  rw [portOuter.value]
  simp only [portLabel,portInner,add_sub_right_comm i 1 s]
  generalize i-s = j
  match j with
  | 0 | 1 | 2 | 3 | 4 => rfl

theorem portInner.unique (h : ringFills (portOuter s) r) : r = portInner s := by
  have c := portInner.fills s
  unfold portOuter at h c
  rw [starPorts.turn] at h c
  exact ringFills.unique (pentagram.good (portFace.good s)) h c
end Frontier

end Xinghan.Plane
