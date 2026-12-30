import OuterWeights

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}
variable [Fintype V]

abbrev catalogue (V : Type) [Fintype V] := (Finset.univ : Finset V).toList

lemma catalogue_support (A : Reduction.Graph V) (x : V) :
    Reduction.Supports (Reduction.cut A x) (catalogue V) :=
  names_support (fun _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩)

lemma as_state (h : Fixed.Good A x f) : ∃ z : Fixed.State A x (catalogue V), z.val = f := by
  refine ⟨⟨f,h,?_⟩,rfl⟩
  intro i hi
  exact False.elim (hi (Finset.mem_toList.mpr (Finset.mem_univ _)))

variable {all : List (Fixed.State A x (catalogue V))}

lemma filtered_size (nd : all.Nodup) (total : ∀ z, z ∈ all)
    (P : (V → Hue) → Prop) [DecidablePred P] :
    (all.filter fun z => decide (P z.val)).length = ((everyRecord A x).filter P).card := by
  rw [←List.toFinset_card_of_nodup (nd.filter _)]
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    have e := (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property.1⟩,
      of_decide_eq_true e⟩
  · exact fun _ _ _ _ t => Subtype.ext t
  · intro g hg
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hg
    obtain ⟨z,eq⟩ := as_state ((whole_stable A x).valid _ u)
    exact ⟨z,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨total _,decide_eq_true (eq.symm ▸ v)⟩),eq⟩

theorem catalogue_size (nd : all.Nodup) (total : ∀ z, z ∈ all) :
    all.length = (everyRecord A x).card := by
  simpa using filtered_size nd total (fun _ => True)

lemma marked_zero (k : Fixed.Wheel A x y) (bad : ¬ Reduction.DoubleUse A x)
    (z : Fixed.State A x (catalogue V)) :
    flank A x (y q) (y p) (y r) z.val ↔ Fixed.phase k z = 0 := by
  have a := Fixed.actual k bad z
  have b : Shadow.Merge (z.val ∘ y) p ↔ Fixed.phase k z = 0 := by
    rw [a.unique,Fixed.phase,Fixed.index_zero]
    exact eq_comm
  refine ⟨fun u => b.mp u.2,?_⟩
  intro n
  have h : Fixed.root k z = p := Fixed.index_zero.mp n
  rw [h] at a
  have read (i : Seat) : z.val (y i) = Fixed.ink k z (Shadow.raw i) := by
    simpa only [comp_apply,Shadow.at_p] using a.read i
  have point (i : Seat) (e : z.val (y i) = z.val (y q)) : y i = y q := by
    have r := a.separate ((read i).symm.trans (e.trans (read q)))
    cases i <;> first | rfl | cases r
  refine ⟨?_,b.mpr n⟩
  intro i hi e
  have m := (k.rim.2 _).mpr hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact point p e
  · rfl
  · exact point r e
  · exact point s e
  · exact point t e

end Xinghan.Plane
