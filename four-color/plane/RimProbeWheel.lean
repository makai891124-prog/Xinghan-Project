import RimProbeRotate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Shadow (Seat)
open Shadow.Seat
open Classical
variable {V : Type} {R : V → V → Prop} {S : Finset V} {A : Reduction.Graph V}
variable {x : V} {y : Seat → V} {f : V → Hue} {l : List Ink}


variable [Fintype V]

/-- If a nonempty hole has no extension, it nevertheless passes
    every simple test. No boundary rows are postulated. -/
theorem due_to_return (k : Fixed.Wheel A x y) (bad : ¬ Boundary.Colorable A.edge)
    (h : Boundary.Colorable (Reduction.cut A x).edge) :
    Elementary (actual A x y) 5 := by
  intro P i d
  induction P generalizing y with
  | pair | tri => simp [Probe.size] at d
  | rotate P ih =>
    obtain ⟨_,⟨f,u,rfl⟩,v⟩ := ih (k.view t) i d
    exact ⟨_,(visible k u).1,_,v,(view_turn y f).symm⟩
  | ear P _ =>
    have a : Simple P := i
    have j : P.size = 4 := by rw [Probe.size] at d;omega
    exact root_pop (safe_pass a.legal (j.symm ▸ Safe.four (block_pop k bad h)))
  | fold P _ =>
    have a : Simple P := i
    have j : P.size = 3 := by rw [Probe.size] at d;omega
    exact root_join (safe_pass a.legal (j.symm ▸ Safe.three (block_join k bad h)))
  | swap => exact i.elim

omit [Fintype V] in
lemma cut_ready (k : CriticalNet R S) (g : x ∈ S) :
    Boundary.Colorable (Reduction.cut (asGraph k.simple) x).edge := by
  obtain ⟨f,h⟩ := palette_iff.mp (on_omission k g)
  exact ⟨f,fun i j e => h _ _ ⟨e.2.1,e.2.2,e.1⟩⟩

theorem hypothetical (k : CriticalNet R S) (g : x ∈ degreeFive R S) :
    ∃ y, Fixed.Wheel (asGraph k.simple) x y ∧
      Elementary (actual (asGraph k.simple) x y) 5 ∧
      ¬ Pass (actual (asGraph k.simple) x y) (hub 2) := by
  obtain ⟨y,w⟩ := wheel_at k.simple k.drawn k.names (local_ring k g)
  have n := (critical_graph k).bad
  exact ⟨_,w,due_to_return w n (cut_ready k (Finset.mem_filter.mp g).1),
    mt (actual_hub w).mp n⟩

end Frontier

end Xinghan.Plane
