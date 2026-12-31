import RimProbeGridExtend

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
variable {I J H : Finset Hue} {r s : Hue}

theorem isolatedPair.blocks_match (m : Neighbours R) (u : isolatedPair R z x y) :
    soloPaint R (echoPaint z x y) x y ∧ soloPaint R (echoPaint z y x) x y ∧
    ¬∃ σ, gridMatch (echoPaint z x y) (echoPaint z y x) x σ := by
  have h := echoPaint.solo m u.legal u.link u.left
  have k := echoPaint.solo m u.legal (m.back _ _ u.link) u.right
  refine ⟨h,k.rev m,?_⟩
  rintro ⟨σ,f⟩
  have a := f.mark
  have b := (arcPorts.proper m).mp u.legal _ _ u.link
  have d : x ≠ y := fun l => b (congrArg z l)
  simp [echoPaint,d] at a
  obtain ⟨i,c,r⟩ := f.present (z x)
  have j : i ≠ x := by
    rintro rfl
    simp [echoPaint,Ne.symm b] at c
  rw [echoPaint,ite_eq_right j] at c
  have q : echoPaint z y x i = z x := by
    unfold echoPaint
    split <;> first | rfl | exact c
  exact b (f.inj (r.symm.trans (q.trans a.symm)))

theorem isolatedPair.iff (m : Neighbours R) :
    (∃ z, isolatedPair R z x y) ↔
      ∃ z t, soloPaint R z x y ∧ soloPaint R t x y ∧ ¬∃ σ, gridMatch z t x σ := by
  constructor
  · rintro ⟨z,b⟩
    exact ⟨_,_,b.blocks_match m⟩
  rintro ⟨z,t,q,k,n⟩
  exact not_not.mp (fun h => n (gridMatch.of_no_isolated m q k h))

end Frontier

end Xinghan.Plane
