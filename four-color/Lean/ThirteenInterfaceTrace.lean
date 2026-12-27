import ThirteenInterfaceEnds

/-! 保留完整对边表。任一端点切口的整数流出为零，所以非零边每端都还有另一条非零边。 -/

namespace Xinghan.Joint.Interface

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

noncomputable def trace (fs : List (Face V)) (J : V → Prop) :=
  belt fs J (fun _ => True)

theorem at_source (surf : Surface G.edge Y fs) (off : ∀ i, ¬J (Y i)) (K : V → Prop) :
    out (trace fs J) K = 0 := by
  have t : flatOff G J (diff K) := by
    intro i j k _ _ _ _ _ _
    unfold diff
    omega
  have m := belt_border surf off t (diff_skew K) (fun _ => True)
  have d : belt fs J (fun _ => ¬True) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨_,_,_,n,_⟩ := mem_belt.mp h
    exact n trivial
  rw [d] at m
  have r : total (border Y) (diff K) = 0 := by
    simp [border,total,diff]
    omega
  rw [r,show total ([] : List (Edge V)) (diff K) = 0 from rfl,Int.add_zero] at m
  exact m

theorem another_edge (surf : Surface G.edge Y fs) (off : ∀ i, ¬J (Y i))
    (p : flow (trace fs J) a b ≠ 0) : ∃ z, z ≠ b ∧ flow (trace fs J) a z ≠ 0 := by
  have ab : a ≠ b := by
    intro e
    subst b
    exact p ((flow_skew _).diag _)
  apply Classical.byContradiction
  intro no
  have s : ∀ i j, i = a → ¬j = a → flow (trace fs J) i j ≠ 0 → i = a ∧ j = b := by
    rintro _ j rfl _ h
    exact ⟨rfl,Classical.byContradiction fun n => no ⟨j,n,h⟩⟩
  have m := out_single (K := fun i => i = a) rfl ab.symm s
  exact p (m.symm.trans (at_source surf off _))

theorem trace_part (fs : List (Face V)) (m : J u) (l : ¬J a) (r : ¬J b) :
    flow (trace fs J) a b = charge fs u a b +
      flow (belt fs J (fun i => i ≠ u)) a b := by
  have e := Shore.split_one fs J (fun _ => True) u (unitEdge a b) trivial
  simp only [true_and] at e
  unfold charge
  rw [←point_flow fs m l r]
  exact e
end Xinghan.Joint.Interface
