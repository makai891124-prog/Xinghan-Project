import ThirteenFillRimCritical

/-! 固定五邻点中的一根辐条，并预先避开另一点。借其余辐条闭合回路，使指定辐条的净量恰为一。 -/

namespace Xinghan.Joint.FillRim

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Surgery Xinghan.Joint.Eliminate
open Xinghan.Shadow (Seat)
open Xinghan.Ten (border)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

theorem pick_third (r : Rim G v s) (g : 3 ≤ s.length) (a b : V) :
    ∃ i, G.edge v i ∧ i ≠ a ∧ i ≠ b := by
  apply Classical.byContradiction
  intro n
  have h : s ⊆ [a,b] := by
    intro i m
    have k : ¬ (i ≠ a ∧ i ≠ b) := fun t => n ⟨_,(r.2 _).mp m,t⟩
    simp
    grind only
  have := r.1.length_le_of_subset h
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem close_spoke (sup : Supports G s) (k : resilient G s)
    (r : Rim G v l) (g : 3 ≤ l.length) (m : G.edge v a)
    (bv : b ≠ v) (ba : b ≠ a) :
    ∃ D, Travel G.edge a a D ∧ avoids D (fun i => i = b) ∧ flow D a v = 1 := by
  obtain ⟨i,e,f,z⟩ := pick_third r g a b
  have iv : i ≠ v := by rintro rfl; exact G.irr _ e
  have av : a ≠ v := by rintro rfl; exact G.irr _ m
  have p := k v b i a (sup.2 _ _ e).2 (sup.2 _ _ m).2 iv z av ba.symm
  obtain ⟨E,t,u⟩ := from_walk p
  have w : flow E a v = 0 := by
    apply Classical.byContradiction
    intro n
    rcases net_mem n with d|d
    · exact (u _ _ d).2.1 rfl
    exact (u _ _ d).1.1 rfl
  refine ⟨_,.next (G.symm m) (.next e t),avoids_cons.mpr ⟨ba.symm,
    avoids_cons.mpr ⟨bv.symm,u.avoid (fun _ k => k.2)⟩⟩,?_⟩
  unfold flow at w ⊢
  rw [total_cons,total_cons,w]
  simp [unitEdge,unitOf,av,Ne.symm av,f]

end Xinghan.Joint.FillRim
