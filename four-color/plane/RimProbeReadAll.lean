import RimProbeReadA

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


/-- Projection 010101, anchors 0 and 1, signed readout at 2 and 3. -/
lemma Patch.test010101 (h : Patch E u T) :
    weightAt u T (six q0 q1 q2 q3 q2 q3) + weightAt u T (six q0 q1 q2 q3 q0 q3) + weightAt u T (six q0 q1 q2 q3 q0 q1) - weightAt u T (six q0 q1 q2 q1 q2 q3) - weightAt u T (six q0 q1 q2 q1 q0 q3) - weightAt u T (six q0 q1 q2 q1 q0 q1) - weightAt u T (six q0 q1 q0 q2 q3 q1) + weightAt u T (six q0 q1 q0 q1 q2 q3) + weightAt u T (six q0 q1 q0 q1 q0 q2) = 0 := by
  let p := six false true false true false true
  let A := fun v : (Bool × Bool) × (Bool × Bool) =>
    weave p (six false false v.1.1 v.1.2 v.2.1 v.2.2)
  have pin (v) : pins p 0 1 (A v) := ⟨rfl,rfl,rfl⟩
  have b (v) : (A v 2).2 = v.1.1 ∧ (A v 3).2 = v.1.2 := ⟨rfl,rfl⟩
  have cover (t : Six) (n : nearSix t) (o : pins p 0 1 t) : ∃ v, A v = t := by
    obtain ⟨g,h0,h1⟩ := o
    refine ⟨(((t 2).2,(t 3).2),((t 4).2,(t 5).2)),weave_eq g ?_⟩
    exact six_ext h0 h1 rfl rfl rfl rfl
  have z := width_grid (A:=A) (p:=p) (i:=0) (j:=1) (k:=2) (l:=3) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (by
      intro x y d
      have a (i : Fin 6) : (A x i).2 = (A y i).2 :=
        congrArg (fun c : Hue => c.2) (congrFun d i)
      exact Prod.ext (Prod.ext (a 2) (a 3)) (Prod.ext (a 4) (a 5))) pin cover b
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Bool.true_eq_false,Bool.false_eq_true,
    ite_true,ite_false,one_mul,neg_one_mul] at z
  simp only [A,p,woven] at z
  change (((weightAt u T (six q0 q2 q1 q3 q1 q3) + weightAt u T (six q0 q2 q1 q3 q1 q2)) + (weightAt u T (six q0 q2 q1 q3 q0 q3) + weightAt u T (six q0 q2 q1 q3 q0 q2))) +
    ((-weightAt u T (six q0 q2 q1 q2 q1 q3) + -weightAt u T (six q0 q2 q1 q2 q1 q2)) + (-weightAt u T (six q0 q2 q1 q2 q0 q3) + -weightAt u T (six q0 q2 q1 q2 q0 q2)))) +
    (((-weightAt u T (six q0 q2 q0 q3 q1 q3) + -weightAt u T (six q0 q2 q0 q3 q1 q2)) + (-weightAt u T (six q0 q2 q0 q3 q0 q3) + -weightAt u T (six q0 q2 q0 q3 q0 q2))) +
    ((weightAt u T (six q0 q2 q0 q2 q1 q3) + weightAt u T (six q0 q2 q0 q2 q1 q2)) + (weightAt u T (six q0 q2 q0 q2 q0 q3) + weightAt u T (six q0 q2 q0 q2 q0 q2)))) = 0 at z
  rw [h.relabel (t:=(six q0 q2 q1 q3 q1 q3)) (s:=(six q0 q1 q2 q3 q2 q3))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.blank (t:=(six q0 q2 q1 q3 q1 q2)) q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.relabel (t:=(six q0 q2 q1 q3 q0 q3)) (s:=(six q0 q1 q2 q3 q0 q3))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q0 q2 q1 q3 q0 q2)) (s:=(six q0 q1 q2 q3 q0 q1))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q0 q2 q1 q2 q1 q3)) (s:=(six q0 q1 q2 q1 q2 q3))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.blank (t:=(six q0 q2 q1 q2 q1 q2)) q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.relabel (t:=(six q0 q2 q1 q2 q0 q3)) (s:=(six q0 q1 q2 q1 q0 q3))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q0 q2 q1 q2 q0 q2)) (s:=(six q0 q1 q2 q1 q0 q1))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.blank (t:=(six q0 q2 q0 q3 q1 q3)) q1 q2 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.relabel (t:=(six q0 q2 q0 q3 q1 q2)) (s:=(six q0 q1 q0 q2 q3 q1))
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.blank (t:=(six q0 q2 q0 q3 q0 q3)) q1 q2 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.blank (t:=(six q0 q2 q0 q3 q0 q2)) q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.relabel (t:=(six q0 q2 q0 q2 q1 q3)) (s:=(six q0 q1 q0 q1 q2 q3))
      (perm6 q0 q2 q1 q3 (palette q0 q2 q1 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.blank (t:=(six q0 q2 q0 q2 q1 q2)) q1 q3 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.relabel (t:=(six q0 q2 q0 q2 q0 q3)) (s:=(six q0 q1 q0 q1 q0 q2))
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.blank (t:=(six q0 q2 q0 q2 q0 q2)) q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩] at z
  omega

end Frontier

end Xinghan.Plane
