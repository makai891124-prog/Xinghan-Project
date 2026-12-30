import MixTake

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


def Proper (S : Set V) := Odd S.ncard ∧ 1 < S.ncard ∧ 1 < Sᶜ.ncard

def Tight (L : Network D V) (w : D → ℚ) := ∃ S, Proper S ∧ cut L w S = 1

lemma Feasible.even (p : Feasible L w) : Even (Fintype.card V) := by
  rw [Nat.even_iff]
  by_contra n
  have t : Odd (Set.univ : Set V).ncard := by
    rw [Nat.odd_iff,Set.ncard_univ,Nat.card_eq_fintype_card]
    omega
  have z := p.lower _ t
  simp [cut,Network.out] at z
  exact not_le.mpr zero_lt_one z

lemma odd_other (h : Even (Fintype.card V)) (t : Odd S.ncard) : Odd Sᶜ.ncard := by
  have e := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at e
  rw [Nat.even_iff] at h
  rw [Nat.odd_iff] at t ⊢
  omega

lemma Proper.other (p : Feasible L w) (t : Proper S) : Proper Sᶜ :=
  ⟨odd_other p.even t.1,t.2.2,by rw [compl_compl];exact t.2.1⟩

lemma outside (p : UnitLoad L w) (h : Even (Fintype.card V))
    (o : Odd S.ncard) (f : ¬Proper S) : cut L w S = 1 := by
  have q := odd_other h o
  have d : S.ncard = 1 ∨ Sᶜ.ncard = 1 := by
    by_contra n
    apply f
    refine ⟨o,?_⟩
    rw [Nat.odd_iff] at o q
    omega
  rcases d with d|d
  · obtain ⟨i,rfl⟩ := Set.ncard_eq_one.mp d
    exact cut_one p i
  obtain ⟨i,e⟩ := Set.ncard_eq_one.mp d
  rw [←cut_compl p S,e,cut_one p]

omit [Fintype V] in
lemma slack (p : Feasible L w) (n : ¬Tight L w) (t : Proper S) : 1 < cut L w S :=
  lt_of_le_of_ne (p.lower S t.1) (fun e => n ⟨S,t,e.symm⟩)

end Marginal

end Xinghan.Plane
