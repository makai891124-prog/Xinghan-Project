import Seats

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}

variable {A : Reduction.Graph V} {l : List V} {y : Seat → V}

def motionLaw (w : Fixed.Wheel A x y) (hs : Reduction.Supports (Reduction.cut A x) l) :=
  ∀ z : Fixed.State A x l,
    (∀ n, (Return.run (Fixed.tick w hs) z n).val ∘ y = z.val ∘ y ↔ 20 ∣ n) ∧
    ∃ k, 0 < k ∧ Return.run (Fixed.tick w hs) z (20 * k) = z

theorem state_from_cut (hc : Boundary.Colorable (Reduction.cut A x).edge)
    (hs : Reduction.Supports (Reduction.cut A x) l) : Nonempty (Fixed.State A x l) := by
  obtain ⟨f,hf⟩ := hc
  let g : V → Boundary.Color := fun i => if i ∈ l then f i else (false,false)
  refine ⟨g,?_,?_⟩
  · intro i j e
    obtain ⟨a,b⟩ := hs.2 i j e
    simp only [g,ite_eq_left a,ite_eq_left b]
    exact hf _ _ e
  · exact fun _ n => ite_eq_right n

theorem all_motion (w : Fixed.Wheel A x y) (hs : Reduction.Supports (Reduction.cut A x) l)
    (bad : ¬Reduction.DoubleUse A x) : motionLaw w hs :=
  fun z => ⟨Return.boundary_iff w hs bad z,Return.full_return w hs bad z⟩

def equalPlaces (w : Fixed.Wheel A x y) (l : List V) : Prop :=
  ∀ all : List (Fixed.State A x l), all.Nodup → (∀ z, z ∈ all) →
    (∀ i < 5, (OrbitCount.fiber (Fixed.phase w) all i).length =
      (OrbitCount.fiber (Fixed.phase w) all 0).length) ∧
    all.length = 5 * (OrbitCount.fiber (Fixed.phase w) all 0).length

/-- Every degree-five site of the same hypothetical critical graph must
    obey the earlier return and equal-count laws on all its cut states.
    No extra choices at unused names or at the omitted vertex. -/
theorem every_critical_clock (z : CriticalNet R S) (hx : x ∈ degreeFive R S) :
    ∃ (y : Seat → V) (w : Fixed.Wheel (asGraph z.simple) x y)
      (hs : Reduction.Supports (Reduction.cut (asGraph z.simple) x) (S.erase x).toList),
      Nonempty (Fixed.State (asGraph z.simple) x (S.erase x).toList) ∧
      motionLaw w hs ∧ equalPlaces w (S.erase x).toList := by
  obtain ⟨y,w⟩ := critical_wheel z hx
  have c := critical_graph z
  have bad := c.no_double w.rim (by simp)
  have sup : CoversNames (Reduction.cut (asGraph z.simple) x).edge (S.erase x) := by
    rintro i j ⟨e,a,b⟩
    exact ⟨Finset.mem_erase.mpr ⟨a,(z.names _ _ e).1⟩,Finset.mem_erase.mpr ⟨b,(z.names _ _ e).2⟩⟩
  have hs := names_support sup
  have hx' := Finset.mem_toList.mpr (Finset.mem_filter.mp hx).1
  refine ⟨y,w,hs,state_from_cut (c.deleted hx') hs,all_motion w hs bad,?_⟩
  intro all nd total
  exact ⟨Fixed.equal_diagonals w hs bad nd total,Fixed.count_diagonals w hs bad nd total⟩

end Xinghan.Plane
