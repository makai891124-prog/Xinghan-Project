import RimProbeFibres

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}


lemma no_apex_on_rim (hr : Neighbours R) (z : ApexRim R x u) (i : Fin n) :
    u i ≠ x := (hr.diff _ _ (z.spoke i)).symm

lemma rim_lift (z : ApexRim R x u) (r : Fin n → Fin n) (p : R (u i) (u j))
    (v : r i = a) (w : r j = b) (d : a ≠ b) :
    quotientAdj R (onRimMap u r) (u a) (u b) :=
  ⟨fun k => d (z.inj k),_,_,p,(onRim_eq z.inj _).trans (congrArg u v),
   (onRim_eq z.inj _).trans (congrArg u w)⟩

variable [Fintype V]

/-- Contract four consecutive arcs. Two alternating chords would complete K5. -/
theorem no_chords (hr : Neighbours R) (p : Drawn R) (z : ApexRim R x u)
    (e : a < b) (g : b < c) (h : c < d)
    (v : R (u a) (u c)) (w : R (u b) (u d)) : False := by
  let r := fourRuns a b c d
  let m := onRimMap u r
  have xa : m x = x := offRim_eq (no_apex_on_rim hr z)
  have fix (i : Fin n) (f : r i = i) : m (u i) = u i :=
    (onRim_eq z.inj _).trans (congrArg u f)
  have fa : m (u a) = u a := fix _ (ite_eq_left e)
  have fb : m (u b) = u b := fix _ (by unfold r fourRuns; split_ifs <;> omega)
  have fc : m (u c) = u c := fix _ (by unfold r fourRuns; split_ifs <;> omega)
  have fd : m (u d) = u d := fix _ (by unfold r fourRuns; split_ifs <;> omega)
  refine exclude_five (quotient_undirected hr m) (four_drawn hr p z e g h)
    (fixed_edge hr xa fa (z.spoke a)) (fixed_edge hr xa fb (z.spoke b))
    (fixed_edge hr xa fc (z.spoke c)) (fixed_edge hr xa fd (z.spoke d))
    ?_ (fixed_edge hr fa fc v) ?_ ?_ (fixed_edge hr fb fd w) ?_
  · let j : Fin n := ⟨b.val-1,by omega⟩
    have s : j.val + 1 = b.val := by unfold j; simp; omega
    exact rim_lift z r (z.step s) (by unfold r fourRuns; split_ifs <;> omega)
      (by unfold r fourRuns; split_ifs <;> omega) e.ne
  · let i : Fin n := ⟨n-1,by omega⟩
    let j : Fin n := ⟨0,by omega⟩
    have s : i.val + 1 = n := by unfold i; simp; omega
    have t : j.val = 0 := rfl
    exact rim_lift z r (hr.back _ _ (z.close s t)) (by unfold r fourRuns; split_ifs <;> omega)
      (by unfold r fourRuns; split_ifs <;> omega) (by omega)
  · let j : Fin n := ⟨c.val-1,by omega⟩
    have s : j.val + 1 = c.val := by unfold j; simp; omega
    exact rim_lift z r (z.step s) (by unfold r fourRuns; split_ifs <;> omega)
      (by unfold r fourRuns; split_ifs <;> omega) g.ne
  · let j : Fin n := ⟨d.val-1,by omega⟩
    have s : j.val + 1 = d.val := by unfold j; simp; omega
    exact rim_lift z r (z.step s) (by unfold r fourRuns; split_ifs <;> omega)
      (by unfold r fourRuns; split_ifs <;> omega) h.ne

end Frontier

end Xinghan.Plane
