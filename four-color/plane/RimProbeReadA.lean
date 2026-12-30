import RimProbeFrame

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


lemma woven (a b c d e f g h i j k l : Bool) :
    weave (six a b c d e f) (six g h i j k l) = six (a,g) (b,h) (c,i) (d,j) (e,k) (f,l) :=
  six_ext rfl rfl rfl rfl rfl rfl


/-- Projection 000101, anchors 2 and 3, signed readout at 4 and 5. -/
lemma Patch.test000101 (h : Patch E u T) :
    weightAt u T (six q0 q1 q0 q2 q1 q3) - weightAt u T (six q0 q1 q0 q2 q1 q2) = 0 := by
  let p := six false false false true false true
  let A := fun v : Bool × Bool =>
    weave p (six false true false false v.1 v.2)
  have pin (v) : pins p 2 3 (A v) := ⟨rfl,rfl,rfl⟩
  have b (v) : (A v 4).2 = v.1 ∧ (A v 5).2 = v.2 := ⟨rfl,rfl⟩
  have cover (t : Six) (n : nearSix t) (o : pins p 2 3 t) : ∃ v, A v = t := by
    obtain ⟨g,h0,h1⟩ := o
    obtain ⟨d0,d1,d2,d3,d4,d5⟩ := n
    have f1 := forced g (Ne.symm d1) rfl h0
    have f0 := forced g (Ne.symm d0) rfl f1
    refine ⟨((t 4).2,(t 5).2),weave_eq g ?_⟩
    exact six_ext f0 f1 h0 h1 rfl rfl
  have z := clean_grid (A:=A) (p:=p) (i:=2) (j:=3) (k:=4) (l:=5) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (read_grid b) pin cover b
  simp only [A,p,woven] at z
  change weightAt u T (six q0 q1 q0 q2 q1 q3) - weightAt u T (six q0 q1 q0 q2 q1 q2)
    - weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q0 q2 q0 q2) = 0 at z
  rw [h.blank (t:=(six q0 q1 q0 q2 q0 q3)) q2 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.blank (t:=(six q0 q1 q0 q2 q0 q2)) q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩] at z
  omega

/-- Projection 001001, anchors 1 and 2, signed readout at 4 and 5. -/
lemma Patch.test001001 (h : Patch E u T) :
    weightAt u T (six q0 q1 q2 q1 q0 q3) - weightAt u T (six q0 q1 q2 q1 q0 q2) - weightAt u T (six q0 q1 q2 q0 q1 q3) + weightAt u T (six q0 q1 q2 q0 q1 q2) = 0 := by
  let p := six false false true false false true
  let A := fun v : Bool × Bool =>
    weave p (six true false false (!v.1) v.1 v.2)
  have pin (v) : pins p 1 2 (A v) := ⟨rfl,rfl,rfl⟩
  have b (v) : (A v 4).2 = v.1 ∧ (A v 5).2 = v.2 := ⟨rfl,rfl⟩
  have cover (t : Six) (n : nearSix t) (o : pins p 1 2 t) : ∃ v, A v = t := by
    obtain ⟨g,h0,h1⟩ := o
    obtain ⟨d0,d1,d2,d3,d4,d5⟩ := n
    have f0 := forced g (Ne.symm d0) rfl h0
    have f3 := forced g (Ne.symm d3) rfl (rfl : (t 4).2 = (t 4).2)
    refine ⟨((t 4).2,(t 5).2),weave_eq g ?_⟩
    exact six_ext f0 h0 h1 f3 rfl rfl
  have z := clean_grid (A:=A) (p:=p) (i:=1) (j:=2) (k:=4) (l:=5) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (read_grid b) pin cover b
  simp only [A,p,woven] at z
  change weightAt u T (six q1 q0 q2 q0 q1 q3) - weightAt u T (six q1 q0 q2 q0 q1 q2)
    - weightAt u T (six q1 q0 q2 q1 q0 q3) + weightAt u T (six q1 q0 q2 q1 q0 q2) = 0 at z
  rw [h.relabel (t:=(six q1 q0 q2 q0 q1 q3)) (s:=(six q0 q1 q2 q1 q0 q3))
      (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q1 q0 q2 q0 q1 q2)) (s:=(six q0 q1 q2 q1 q0 q2))
      (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q1 q0 q2 q1 q0 q3)) (s:=(six q0 q1 q2 q0 q1 q3))
      (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q1 q0 q2 q1 q0 q2)) (s:=(six q0 q1 q2 q0 q1 q2))
      (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)] at z
  omega

/-- Projection 001010, anchors 2 and 3, signed readout at 4 and 5. -/
lemma Patch.test001010 (h : Patch E u T) :
    weightAt u T (six q0 q1 q2 q0 q3 q1) - weightAt u T (six q0 q1 q2 q0 q2 q1) = 0 := by
  let p := six false false true false true false
  let A := fun v : Bool × Bool =>
    weave p (six (!v.2) (!(!v.2)) false false v.1 v.2)
  have pin (v) : pins p 2 3 (A v) := ⟨rfl,rfl,rfl⟩
  have b (v) : (A v 4).2 = v.1 ∧ (A v 5).2 = v.2 := ⟨rfl,rfl⟩
  have cover (t : Six) (n : nearSix t) (o : pins p 2 3 t) : ∃ v, A v = t := by
    obtain ⟨g,h0,h1⟩ := o
    obtain ⟨d0,d1,d2,d3,d4,d5⟩ := n
    have f0 := forced g d5 rfl (rfl : (t 5).2 = (t 5).2)
    have f1 := forced g d0 rfl f0
    refine ⟨((t 4).2,(t 5).2),weave_eq g ?_⟩
    exact six_ext f0 f1 h0 h1 rfl rfl
  have z := clean_grid (A:=A) (p:=p) (i:=2) (j:=3) (k:=4) (l:=5) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (read_grid b) pin cover b
  simp only [A,p,woven] at z
  change weightAt u T (six q0 q1 q2 q0 q3 q1) - weightAt u T (six q1 q0 q2 q0 q3 q0)
    - weightAt u T (six q0 q1 q2 q0 q2 q1) + weightAt u T (six q1 q0 q2 q0 q2 q0) = 0 at z
  rw [h.blank (t:=(six q1 q0 q2 q0 q3 q0)) q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,
    h.blank (t:=(six q1 q0 q2 q0 q2 q0)) q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩] at z
  omega

end Frontier

end Xinghan.Plane
