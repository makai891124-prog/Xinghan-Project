import RimProbeSaturated

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}

lemma four_cells {A : (Bool × Bool) → Six} {i j k l : Fin 6} {p : Fin 6 → Bool}
    (h : Saturated E u T) (d : i < j) (e : j < k) (g : k < l) (a : alt p i j k l)
    (inj : Injective A) (pin : ∀ x, pins p i j (A x))
    (total : ∀ t, nearSix t → pins p i j t → ∃ x, A x = t)
    (b : ∀ x, (A x k).2 = x.1 ∧ (A x l).2 = x.2) :
    weightAt u T (A (true,true)) - weightAt u T (A (true,false))
       - weightAt u T (A (false,true)) + weightAt u T (A (false,false)) = 0 := by
  have z := grid_zero h.disk h.flex d e g a A inj pin (fun f r => total _ (h.around f r))
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,product4,parity,
      (fun x => (pin x).2.1),(fun x => (pin x).2.2),
      (fun x => (b x).1),(fun x => (b x).2),
      Bool.false_eq_true,ite_false,ite_true] at z
  omega

/-- Projection 000101, anchors 2 and 3, signed readout at 4 and 5. -/
lemma Saturated.test000101 (h : Saturated E u T) :
    weightAt u T (six q0 q1 q0 q2 q1 q3) = weightAt u T (six q0 q1 q0 q2 q0 q3) := by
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
  have z := four_cells (A:=A) (p:=p) (i:=2) (j:=3) (k:=4) (l:=5) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (read_grid b) pin cover b
  simp only [A,p,woven] at z
  change weightAt u T (six q0 q1 q0 q2 q1 q3) - weightAt u T (six q0 q1 q0 q2 q1 q2)
    - weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q0 q2 q0 q2) = 0 at z
  rw [h.absent (t:=(six q0 q1 q0 q2 q1 q2)) q3 (by decide),
    h.absent (t:=(six q0 q1 q0 q2 q0 q2)) q3 (by decide)] at z
  omega

/-- Projection 011011, anchors 0 and 2, signed readout at 3 and 5. -/
lemma Saturated.test011011 (h : Saturated E u T) :
    weightAt u T (six q0 q1 q2 q3 q1 q2) = weightAt u T (six q0 q1 q2 q3 q2 q1) := by
  let p := six false true true false true true
  let A := fun v : Bool × Bool =>
    weave p (six false true false v.1 (!v.2) v.2)
  have pin (v) : pins p 0 2 (A v) := ⟨rfl,rfl,rfl⟩
  have b (v) : (A v 3).2 = v.1 ∧ (A v 5).2 = v.2 := ⟨rfl,rfl⟩
  have cover (t : Six) (n : nearSix t) (o : pins p 0 2 t) : ∃ v, A v = t := by
    obtain ⟨g,h0,h1⟩ := o
    obtain ⟨d0,d1,d2,d3,d4,d5⟩ := n
    have f1 := forced g (Ne.symm d1) rfl h1
    have f4 := forced g (Ne.symm d4) rfl (rfl : (t 5).2 = (t 5).2)
    refine ⟨((t 3).2,(t 5).2),weave_eq g ?_⟩
    exact six_ext h0 f1 h1 rfl f4 rfl
  have z := four_cells (A:=A) (p:=p) (i:=0) (j:=2) (k:=3) (l:=5) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (read_grid b) pin cover b
  simp only [A,p,woven] at z
  change weightAt u T (six q0 q3 q2 q1 q2 q3) - weightAt u T (six q0 q3 q2 q1 q3 q2)
    - weightAt u T (six q0 q3 q2 q0 q2 q3) + weightAt u T (six q0 q3 q2 q0 q3 q2) = 0 at z
  rw [h.relabel (t:=(six q0 q3 q2 q1 q2 q3)) (s:=(six q0 q1 q2 q3 q2 q1))
      (perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q0 q3 q2 q1 q3 q2)) (s:=(six q0 q1 q2 q3 q1 q2))
      (perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.absent (t:=(six q0 q3 q2 q0 q2 q3)) q1 (by decide),
    h.absent (t:=(six q0 q3 q2 q0 q3 q2)) q1 (by decide)] at z
  omega

/-- Projection 010110, anchors 1 and 2, signed readout at 4 and 5. -/
lemma Saturated.test010110 (h : Saturated E u T) :
    weightAt u T (six q0 q1 q0 q1 q2 q3) + weightAt u T (six q0 q1 q2 q3 q1 q2) = weightAt u T (six q0 q1 q0 q2 q1 q3) + weightAt u T (six q0 q1 q2 q1 q3 q2) := by
  let p := six false true false true true false
  let A := fun v : Bool × Bool =>
    weave p (six (!v.2) false false (!v.1) v.1 v.2)
  have pin (v) : pins p 1 2 (A v) := ⟨rfl,rfl,rfl⟩
  have b (v) : (A v 4).2 = v.1 ∧ (A v 5).2 = v.2 := ⟨rfl,rfl⟩
  have cover (t : Six) (n : nearSix t) (o : pins p 1 2 t) : ∃ v, A v = t := by
    obtain ⟨g,h0,h1⟩ := o
    obtain ⟨d0,d1,d2,d3,d4,d5⟩ := n
    have f0 := forced g d5 rfl (rfl : (t 5).2 = (t 5).2)
    have f3 := forced g (Ne.symm d3) rfl (rfl : (t 4).2 = (t 4).2)
    refine ⟨((t 4).2,(t 5).2),weave_eq g ?_⟩
    exact six_ext f0 h0 h1 f3 rfl rfl
  have z := four_cells (A:=A) (p:=p) (i:=1) (j:=2) (k:=4) (l:=5) h
    (by decide) (by decide) (by decide) ⟨by unfold p; decide,rfl,rfl⟩
    (read_grid b) pin cover b
  simp only [A,p,woven] at z
  change weightAt u T (six q0 q2 q0 q2 q3 q1) - weightAt u T (six q1 q2 q0 q2 q3 q0)
    - weightAt u T (six q0 q2 q0 q3 q2 q1) + weightAt u T (six q1 q2 q0 q3 q2 q0) = 0 at z
  rw [h.relabel (t:=(six q0 q2 q0 q2 q3 q1)) (s:=(six q0 q1 q0 q1 q2 q3))
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q1 q2 q0 q2 q3 q0)) (s:=(six q0 q1 q2 q1 q3 q2))
      (perm6 q2 q0 q1 q3 (palette q1 q2 q0 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q0 q2 q0 q3 q2 q1)) (s:=(six q0 q1 q0 q2 q1 q3))
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(six q1 q2 q0 q3 q2 q0)) (s:=(six q0 q1 q2 q3 q1 q2))
      (perm6 q2 q0 q1 q3 (palette q1 q2 q0 q3) ⟨rfl,rfl,rfl,rfl⟩) (six_ext rfl rfl rfl rfl rfl rfl)] at z
  omega

end Frontier

end Xinghan.Plane
