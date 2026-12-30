import OldCritical

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}

def seats (a b c d e : V) : Seat → V
  | p => a
  | q => b
  | r => c
  | s => d
  | t => e

theorem wheel_at (h : Neighbours R) (hp : Drawn R) (hs : CoversNames R S)
    (w : RingData R (friends R S x)) :
    ∃ y : Seat → V, Fixed.Wheel (asGraph h) x y := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (friends R S x).card by rw [w.size];decide)
  obtain ⟨b,c,d,e,eq,ab,bc,cd,de,ea,_⟩ := rim_order w ha
  have same : [a,b,c,d,e].toFinset = friends R S x := by rw [eq];simp
  have nd : [a,b,c,d,e].Nodup := by
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m:=([a,b,c,d,e] : Multiset V))).mp
      (show [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length from (congrArg Finset.card same).trans w.size)
  refine ⟨seats a b c d e,drawing_planar hp,⟨nd,?_⟩,?_⟩
  · intro i
    change i ∈ [a,b,c,d,e] ↔ R x i
    rw [← List.mem_toFinset,same,friend_mem]
    exact ⟨And.right,fun v => ⟨(hs _ _ v).2,v⟩⟩
  · intro i
    cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ea

theorem critical_wheel (z : CriticalNet R S) (hx : x ∈ degreeFive R S) :
    ∃ y : Seat → V, Fixed.Wheel (asGraph z.simple) x y :=
  wheel_at z.simple z.drawn z.names (local_ring z hx)

theorem signs_of_double_use (solution : Reduction.MissingFive) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨x,hx,deg⟩ := critical_five z
  obtain ⟨y,w⟩ := critical_wheel z (x:=x) (Finset.mem_filter.mpr ⟨hx,deg⟩)
  have hc := critical_graph z
  have sx := Finset.mem_toList.mpr hx
  exact hc.no_double w.rim (by simp) (solution _ _ _ _ _ w.planar hc.supp hc.no_split sx
    w.rim rfl (hc.deleted sx) (hc.singles x))

theorem real_plane_of_double_use (solution : Reduction.MissingFive) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_double_use solution)

end Xinghan.Plane
