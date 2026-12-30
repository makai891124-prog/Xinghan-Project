import RimProbePortPlace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

lemma ports_three (h : goodWord w) (v : w 1 = w 3) :
    FourNames (pentagram w 0) (pentagram w 1) (pentagram w 4) (Cuts.diff (w 0) (w 4)) := by
  change FourNames (Cuts.diff (w 1) (w 3)) (Cuts.diff (w 3) (w 0))
    (Cuts.diff (w 4) (w 1)) (Cuts.diff (w 0) (w 4))
  rw [← v,show Cuts.diff (w 1) (w 1) = q0 from diff_zero.mpr rfl]
  exact four_offsets _ _ _ (h 0) (fun e => h 3 (v.symm.trans e)) (h 4).symm

lemma pentagram.allowed (h : goodWord w) (v : w 1 = w 3) :
    Surjective (pentagram w) ↔ ¬Surjective w := by
  have k := ports_three h v
  rw [pentagram.distinct h v]
  constructor
  · rintro r ⟨l,m⟩
    obtain ⟨i,t⟩ := r (Cuts.diff (w 0) (w 4))
    match i with
    | 0 => exact k.mv t
    | 1 => exact k.nv t
    | 4 => exact k.uv t
    | 2 => exact m ((by decide : ∀ a b c : Hue, Cuts.diff a b = Cuts.diff a c → b=c)
        (w 0) (w 2) (w 4) t)
    | 3 => exact l ((by decide : ∀ a b c : Hue, Cuts.diff b c = Cuts.diff a c → a=b)
        (w 0) (w 2) (w 4) t)
  intro r t
  rcases four_cover k t with e|e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨1,e.symm⟩
  · exact ⟨4,e.symm⟩
  subst t
  by_cases p : w 0 = w 2
  · exact ⟨3,congrArg (fun z => Cuts.diff z (w 4)) p.symm⟩
  exact ⟨2,congrArg (Cuts.diff (w 0)) (by_contra fun q => r ⟨p,q⟩ : w 2 = w 4)⟩

theorem pentagram.interchange (h : goodWord w) :
    Surjective (pentagram w) ↔ ¬Surjective w := by
  obtain ⟨s,t⟩ := pentagram.place h
  have b := pentagram.allowed (pentagram.rotate h s) t
  rwa [pentagram.shift,pentagram.onto,pentagram.onto] at b
end Frontier

end Xinghan.Plane
