import MixContract

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}


variable {P : D → Prop}

structure Pick (P : D → Prop) (u : D → ℚ) (x : D) : Prop where
  mem : P x
  full : u x = 1
  rest : ∀ y, P y → y ≠ x → u y = 0

lemma Pick.agree (p : Pick P u x) (q : Pick P v x) (h : P y) : u y = v y := by
  by_cases d : y = x
  · rw [d,p.full,q.full]
  rw [p.rest _ h d,q.rest _ h d]

variable [Fintype D] {L : Network D V}

lemma pick_one (p : Integral L u) (e : (∑ x, if P x then u x else 0) = 1) :
    ∃ x, Pick P u x := by
  let X := Finset.univ.filter (fun x => P x ∧ u x = 1)
  have j : (∑ x, if P x then u x else 0) = (X.card : ℚ) := by
    unfold X
    rw [←Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro x _
    rcases p.binary x with k|k <;> simp [k]
  have c : X.card = 1 := by exact_mod_cast j.symm.trans e
  obtain ⟨x,h⟩ := Finset.card_eq_one.mp c
  have g (y : D) : (P y ∧ u y = 1) ↔ y = x := by
    have d : y ∈ X ↔ y = x := by rw [h,Finset.mem_singleton]
    simpa [X] using d
  refine ⟨x,((g x).mpr rfl).1,((g x).mpr rfl).2,?_⟩
  intro y a n
  exact (p.binary y).resolve_right (fun t => n ((g y).mp ⟨a,t⟩))

lemma one_cross (p : Integral (shrink L S) u) :
    ∃ x, Pick (L.out Sᶜ) u x :=
  pick_one p ((new_mass p.loop).symm.trans (p.vertex none))

lemma one_reverse (p : Integral (shrink L S) u) :
    ∃ x, Pick (L.out S) u x := by
  apply pick_one p
  have e := (new_mass p.loop).symm.trans (p.vertex none)
  rw [←e]
  change cut L u S = cut L u Sᶜ
  unfold cut
  rw [← rev_sum L (fun x => if L.out Sᶜ x then u x else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have k : u (L.rev x) = u x := p.symm x
  have t : L.out Sᶜ (L.rev x) ↔ L.out S x := by
    simp [Network.out,Network.dst,L.undo x,and_comm]
  rw [k]
  by_cases z : L.out S x
  · rw [ite_eq_left z,ite_eq_left (t.mpr z)]
  rw [ite_eq_right z,ite_eq_right (mt t.mp z)]

end Marginal

end Xinghan.Plane
