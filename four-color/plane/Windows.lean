import Pieces

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I D : Type} [Fintype R] [Fintype I]


def window (A : R → I → Digit) (y : R → Digit) : Finset I :=
  Finset.univ.filter fun i => dot y (column A i) ≠ 0

lemma in_window (A : R → I → Digit) (y : R → Digit) (i : I) :
    i ∈ window A y ↔ dot y (column A i) ≠ 0 := by simp [window]

theorem extend_window (A : R → I → Digit) (u : R → Digit) :
    ∃ l y, l.Nodup ∧ visibility A l y ≠ 0 ∧ ClosedSupport A l ∧
      ∀ i ∈ window A u, i ∈ l := by
  let good := Finset.univ.filter fun t => window A u ⊆ window A t
  have h : good.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  obtain ⟨y,hy,top⟩ := Finset.exists_max_image good (fun t => (window A t).card) h
  have sub := (Finset.mem_filter.mp hy).2
  refine ⟨(window A y).toList,y, Finset.nodup_toList _,?_,?_,
    fun i hi => Finset.mem_toList.mpr (sub hi)⟩
  · exact (seen_iff _ _ _).mpr fun i hi => (in_window _ _ _).mp (Finset.mem_toList.mp hi)
  · intro t ht i hi
    have he : window A y ⊆ window A t :=
      fun j hj => (in_window _ _ _).mpr ((seen_iff _ _ _).mp ht j (Finset.mem_toList.mpr hj))
    have le := top t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.trans sub he⟩)
    by_contra nr
    exact (Nat.not_lt_of_le le) (Finset.card_lt_card ((Finset.ssubset_iff_of_subset he).mpr
      ⟨i,(in_window _ _ _).mpr nr,fun v => hi (Finset.mem_toList.mpr v)⟩))

/-- Failure forces an odd split even when one prescribes the unselected
    entries before asking for balance. -/
theorem forced_odd (A : R → I → Digit) {l : List I} (nd : l.Nodup)
    (cl : ClosedSupport A l) {y : R → Digit} (hy : visibility A l y ≠ 0)
    {s : I → Digit} (hs : Live s)
    (lost : ¬ ∃ t, Live t ∧ resultVec A t = 0 ∧ ∀ i, i ∉ l → t i = s i) :
    ∃ a b, Pieces A l y a b ∧ evenSlots (visiblePart A l a) = false := by
  by_contra none
  apply lost
  apply parity_balance _ nd cl y hy _ hs
  intro a b hab
  by_contra ne
  exact none ⟨a,b,hab,Bool.eq_false_iff.mpr ne⟩

variable [Fintype D] {G : Hypermap D} {b : D → Bool} {u : D → Digit}

theorem parity_colour (hp : G.Planar) (hc : G.Connected) (h : G.PlainCubic)
    (hb : Pins G b) (hu : Flux G b u) (root : D) (p : R → D)
    (all : ∀ x, b x = true → G.cface root x ∨ ∃ y, G.cface (p y) x)
    {j : D → I} (hj : Grouped G u j) {l : List I} (nd : l.Nodup)
    (cl : ClosedSupport (fun y => matrix G u j (p y)) l)
    (y : R → Digit) (hy : visibility (fun z => matrix G u j (p z)) l y ≠ 0)
    (he : EvenPieces (fun z => matrix G u j (p z)) l y) : G.FourColorable := by
  have hs : Live (fun _ : I => 1) := fun _ => (show (1 : Digit) ≠ 0 by decide)
  obtain ⟨s,hs0,eq,_⟩ := parity_balance _ nd cl y hy he hs
  have hf := vary_flux hu hj hs0
  apply colour_pins hp h hb hf
  apply leave_one hp hc h hb hf root (r := (Finset.univ : Finset R).toList.map p)
  · intro x hx
    rcases all x hx with e|⟨a,ha⟩
    · exact Or.inl e
    · exact Or.inr ⟨p a,List.mem_map.mpr
        ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),rfl⟩,ha⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    rw [read_matrix]
    exact congrFun eq a

end Xinghan.Plane
