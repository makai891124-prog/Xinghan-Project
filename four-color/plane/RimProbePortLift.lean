import RimProbePortTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

def missesAt (w : Fin 5 → Hue) (a : Hue) := ∀ i, w i ≠ a

lemma port_absent : ¬Surjective w ↔ ∃ a, missesAt w a := by
  simp only [Surjective,missesAt,not_forall,not_exists,ne_eq]

lemma missesAt.unique (h : goodWord w) (u : missesAt w a) (v : missesAt w b) : a=b := by
  obtain ⟨s,t⟩ := pentagram.place h
  let r := ringShift w s
  have m : goodWord r := pentagram.rotate h s
  have l : FourNames (r 0) (r 1) (r 4) a :=
    ⟨m 0,(m 4).symm,u _,fun e => m 3 (t.symm.trans e),u _,u _⟩
  rcases four_cover l b with q|q|q|q
  · exact (v _ q.symm).elim
  · exact (v _ q.symm).elim
  · exact (v _ q.symm).elim
  · exact q.symm

lemma port_equal (d : ∀ i, portLabel w i = portLabel r i) :
    ∃ a, ∀ i, w i = Cuts.diff a (r i) := by
  let t (i : Fin 5) := Cuts.diff (w i) (r i)
  have e (i : Fin 5) : t (i+1) = t i :=
    (by decide : ∀ a b c d : Hue, Cuts.diff a b = Cuts.diff c d →
      Cuts.diff b d = Cuts.diff a c) _ _ _ _ (d i)
  have f (i : Fin 5) : t i = t 0 := by
    match i with
    | 0 => rfl
    | 1 => exact e 0
    | 2 => exact (e 1).trans (e 0)
    | 3 => exact (e 2).trans ((e 1).trans (e 0))
    | 4 => exact (e 4).symm
  refine ⟨t 0,fun i => ?_⟩
  rw [← f i]
  exact (by decide : ∀ a b : Hue, a = Cuts.diff (Cuts.diff a b) b) _ _

lemma port_translate (a : Hue) (w : Fin 5 → Hue) (i : Fin 5) :
    portLabel (fun j => Cuts.diff a (w j)) i = portLabel w i :=
  (by decide : ∀ x y z : Hue, Cuts.diff (Cuts.diff x y) (Cuts.diff x z) =
    Cuts.diff y z) a _ _
end Frontier

end Xinghan.Plane
