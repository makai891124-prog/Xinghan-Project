import MixSeats

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]

variable [Fintype V]


variable {s : V → D}

def place (L : Network D V) (s : V → D) (x : D) : ℚ :=
  if x = align L s (L.src x) then 1 else 0

lemma Seats.rev_eq (t : Seats L w s) (p : UnitLoad L w) (x : D) :
    L.rev x = align L s (L.src (L.rev x)) ↔ x = align L s (L.src x) := by
  have one (y : D) (e : y = align L s (L.src y)) :
      L.rev y = align L s (L.src (L.rev y)) := by
    have a := t.orient p (L.src y)
    rw [←e] at a
    exact a.symm
  refine ⟨?_,one x⟩
  intro d
  have a := one _ d
  rw [L.undo] at a
  exact a

lemma Seats.uses (t : Seats L w s) (p : UnitLoad L w) : Uses w (place L s) := by
  intro x d
  by_cases y : x = align L s (L.src x)
  · have a := t.active p (L.src x)
    rw [←y] at a
    exact a
  exact False.elim (d (ite_eq_right y))

lemma Seats.pure (t : Seats L w s) (p : UnitLoad L w) : Integral L (place L s) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x
    unfold place
    split <;> norm_num
  · intro x
    simp only [place,t.rev_eq p]
  · intro x e
    by_contra n
    exact (t.uses p _ n).ne' (p.loop x e)
  · intro i
    rw [mass,Finset.sum_eq_single_of_mem (align L s i) (Finset.mem_univ _)]
    · rw [ite_eq_left (t.owner _),place,t.owner,ite_eq_left rfl]
    intro y _ n
    split
    next u => rw [place,u,ite_eq_right n]
    rfl
  intro x
  unfold place
  split
  · exact Or.inr rfl
  exact Or.inl rfl

theorem supported (p : Feasible L w) : ∃ u, Integral L u ∧ Uses w u := by
  obtain ⟨s,t⟩ := seats_found p
  exact ⟨_,t.pure p.toUnitLoad,t.uses p.toUnitLoad⟩

end Marginal

end Xinghan.Plane
