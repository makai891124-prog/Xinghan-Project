import RimProbeRiseDual

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

/-- When a vertex uses its second entry, this arc forces the next vertex
    to do the same. The two records may have different erroneous edges. -/
def forceArc (R : V → V → Prop) (z t : S → Hue) (i j : S) : Prop :=
  R i j ∧ t i = z j

def copyOn (z t : S → Hue) (U : S → Prop) (i : S) : Hue :=
  if U i then t i else z i

def keepsArcs (R : V → V → Prop) (z t : S → Hue) (U : S → Prop) :=
  ∀ i j, U i → forceArc R z t i j → U j

lemma keepsArcs.path (h : keepsArcs R z t U) (a : U x)
    (b : connect (forceArc R z t) x u) : U u := by
  induction b with
  | refl => exact a
  | tail _ q ih => exact h _ _ ih q

lemma keepsArcs.reachable (R : V → V → Prop) (z t : S → Hue) (x : S) :
    keepsArcs R z t (connect (forceArc R z t) x) :=
  fun _ _ a b => connect_trans a (connect_of_rel b)

lemma copyOn.in_set (h : U i) (z t : S → Hue) : copyOn z t U i = t i :=
  ite_eq_left h

lemma copyOn.out_set (h : ¬U i) (z t : S → Hue) : copyOn z t U i = z i :=
  ite_eq_right h

end Frontier

end Xinghan.Plane
