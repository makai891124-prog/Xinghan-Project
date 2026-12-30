import MixSegment

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


theorem twin_of_set (r : Bank G U p) (m : Wide h p u) (n : Narrow h p v e)
    (t : Shut (net h) u v U W) (bnd : ∀ i, site G (p i) ∈ W ↔ i = a ∨ i = b)
    (d1 : FiveApart a b c d e) (d2 : Exhausts a b c d e) :
    Twin h U p u a b c d := by
  refine ⟨v,W,⟨n.legal,t,d1.1.1,?_⟩,
    n.legal,t.other m.legal.1 n.legal.1,d1.1.2.2.2.2.2,?_⟩
  · intro i
    rw [marks_single n,bnd]
    grind [FiveApart]
  intro i
  have l : site G (p i) ∈ U := (r.leaves i).1
  have g := d2 i
  rw [marks_single n,Set.mem_sdiff,bnd]
  grind [FiveApart,Different]

omit [Fintype D] in
lemma remaining [Fintype I] (k : Fintype.card I = 5) (t : Different a b c d) :
    ∃ e, FiveApart a b c d e ∧ Exhausts a b c d e := by
  let F : Finset I := {a,b,c,d}
  have v : F.card = 4 := Finset.card_eq_four.mpr
    ⟨a,b,c,d,t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2,rfl⟩
  have x : F ≠ Finset.univ := fun e => by rw [e,Finset.card_univ,k] at v;contradiction
  have y : ∃ e, e ∉ F := by
    by_contra n
    exact x (Finset.eq_univ_of_forall (fun i => not_not.mp (not_exists.mp n i)))
  obtain ⟨e,j⟩ := y
  have z : insert e F = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem j,v,k])
  simp only [F,Finset.mem_insert,Finset.mem_singleton] at j
  refine ⟨e,⟨t,?_⟩,?_⟩
  · grind
  intro i
  have g : i ∈ insert e F := z.symm ▸ Finset.mem_univ _
  simp only [F,Finset.mem_insert,Finset.mem_singleton] at g
  grind

theorem three_ways [Fintype I] (r : Bank G U p) (m : Wide h p u)
    (k : Fintype.card I = 5) (q : ∀ i, ∃ v, Narrow h p v i) (t : Different a b c d) :
    Twin h U p u a b c d ∨ Twin h U p u a c b d ∨ Twin h U p u a d b c := by
  obtain ⟨i,y,z⟩ := remaining k t
  obtain ⟨v,n⟩ := q i
  obtain ⟨j,W,l,f,g,bnd⟩ := find_pair r m n y.2.1
  rcases z j with w|w|w|w|w
  · exact False.elim (l w)
  · subst j
    exact Or.inl (twin_of_set r m n g bnd y z)
  · subst j
    refine Or.inr (Or.inl (twin_of_set r m n g bnd ?_ ?_))
    · grind [FiveApart,Different]
    intro k
    have := z k
    grind
  · subst j
    refine Or.inr (Or.inr (twin_of_set r m n g bnd ?_ ?_))
    · grind [FiveApart,Different]
    intro k
    have := z k
    grind
  exact False.elim (f w)

end Marginal

end Xinghan.Plane
