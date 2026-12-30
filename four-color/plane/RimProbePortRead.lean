import RimProbeScaleLimits
import Cuts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

/-- Differences on the five sides, indexed from the tail of the side. -/
def portLabel (w : Fin 5 → Hue) (i : Fin 5) := Cuts.diff (w i) (w (i+1))

/-- Read the sides in the order 0,2,4,1,3 and integrate over the Klein group. -/
def pentagram (w : Fin 5 → Hue) (i : Fin 5) := Cuts.diff (w (2*i+1)) (w (2*i+3))

lemma port_zero : portLabel w i = q0 ↔ w i = w (i+1) := diff_zero

lemma port_ok : goodWord w ↔ ∀ i, portLabel w i ≠ q0 := by
  simp only [goodWord,nxt,ne_eq,port_zero]

lemma port_cancel : ∀ x y z : Hue, Cuts.diff (Cuts.diff x y) (Cuts.diff y z) = Cuts.diff z x := by decide

theorem pentagram.read (w : Fin 5 → Hue) (i : Fin 5) :
    portLabel (pentagram w) i = portLabel w (2*i) := by
  unfold portLabel pentagram
  rw [show 2*(i+1)+1=2*i+3 from (by decide : ∀ j : Fin 5, 2*(j+1)+1=2*j+3) i, show 2*(i+1)+3=2*i from
    (by decide : ∀ j : Fin 5, 2*(j+1)+3=2*j) i,port_cancel]

theorem pentagram.good (h : goodWord w) : goodWord (pentagram w) :=
  port_ok.mpr fun i => by rw [pentagram.read];exact port_ok.mp h _

theorem pentagram.shift (w : Fin 5 → Hue) (s : Fin 5) :
    pentagram (ringShift w s) = ringShift (pentagram w) (3*s) := by
  funext i
  simp only [pentagram,ringShift]
  rw [show 2*(3*s+i)=s+2*i from (by decide : ∀ s i : Fin 5,2*(3*s+i)=s+2*i) s i,
    add_assoc,add_assoc]

theorem pentagram.twice (w : Fin 5 → Hue) (i : Fin 5) :
    portLabel (pentagram (pentagram w)) i = portLabel w (-i) := by
  rw [pentagram.read,pentagram.read,
    show 2*(2*i)= -i from (by decide : ∀ i : Fin 5, 2*(2*i)= -i) i]
end Frontier

end Xinghan.Plane
