import SpinWheel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

open Shadow (Seat atSeat)
open Shadow.Seat

variable {A : Reduction.Graph V} {y : Seat → V} {x : V} {T : Tables V} {f : V → Hue}


variable [Fintype V]

theorem one_cut (k : Fixed.Wheel A x y) (m : Flexible (allEdges (Reduction.cut A x).edge) T)
    (v : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) :
    0 < exits y T ↔ ∃ j : Seat,
      dCount (Reduction.cut A x).edge T (Fixed.pos y j q) (Fixed.pos y j t) <
      2 * sCount (Reduction.cut A x).edge T (Fixed.pos y j q) (Fixed.pos y j t) := by
  constructor
  · intro e
    have h := (wheel_ratio k m v).2.mpr e
    by_contra w
    have n (j : Seat) := not_lt.mp (fun d => w ⟨j,d⟩)
    have a := n p
    have b := n q
    have c := n r
    have d := n s
    have g := n t
    simp only [together,opposed,diagonals,addFive] at h
    omega
  rintro ⟨j,g⟩
  by_contra e
  exact (ne_of_lt g) (every_cut k m v (Nat.eq_zero_of_not_pos e) j).2

lemma every_flex (A : Reduction.Graph V) (x : V) :
    Flexible (allEdges (Reduction.cut A x).edge) (everyRecord A x) := by
  apply any_union
  intro b f t a
  have g : Fixed.Good A x f := (Finset.mem_filter.mp t).2
  have w : Kempe.Proper (Reduction.cut A x).edge f := fun ⦃_ _⦄ e => g _ _ e
  rw [single_switch_eq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ e => Kempe.switchAt_proper w _ _ a e⟩

def gapAt (A : Reduction.Graph V) (x : V) (y : Seat → V) :=
  dCount (Reduction.cut A x).edge (everyRecord A x) (y q) (y t) <
  2 * sCount (Reduction.cut A x).edge (everyRecord A x) (y q) (y t)

theorem gap_iff (k : Fixed.Wheel A x y) :
    (∃ j : Seat, gapAt A x (Fixed.pos y j)) ↔ Boundary.Colorable A.edge :=
  (one_cut k (every_flex A x)
    (fun _ t => fun ⦃_ _⦄ e => (whole_stable A x).valid _ t _ _ e)).symm.trans
      ⟨some_exit k (whole_stable A x),solution_counts k⟩

def GapGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V), Drawn R →
    ∀ z : DoorData R S, (∀ x ∈ degreeFive R S, RingData R (friends R S x)) →
    ∃ x ∈ degreeFive R S, ∃ y, Fixed.Wheel (asGraph z.simple) x y ∧
      gapAt (asGraph z.simple) x y

theorem gap_goal_iff : GapGoal ↔ SignGoal := by
  constructor
  · intro sol D _ _ G hp h
    apply (signs_iff hp.planar h).mpr
    by_contra bad
    let _ : Fintype (Lands G) := Fintype.ofFinite _
    obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
    obtain ⟨x,_,y,k,l⟩ := sol R S z.drawn (recorded_data z) (fun _ hx => local_ring z hx)
    have i : Fixed.pos y p = y := by funext j; cases j <;> rfl
    exact (critical_graph z).bad ((gap_iff k).mp ⟨p,by rwa [i]⟩)
  intro sol V ft R S hp h ring
  have pos : 0 < (degreeFive R S).card := lt_of_lt_of_le
    (Nat.add_pos_left (by decide : 0 < 12) _) h.many
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨y,k⟩ := wheel_at h.simple hp h.names (ring x hx)
  obtain ⟨j,w⟩ := (gap_iff k).mpr (palette_iff.mp (colours_of_signs sol h.simple hp))
  exact ⟨x,hx,_,k.view j,w⟩

theorem real_plane_of_gap (solution : GapGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (gap_goal_iff.mp solution)

end Spin

end Xinghan.Plane
