import RimProbeDefinition

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

lemma less_ink {s : Finset Ink} (z : s.card < 4) : ∃ x : Ink, x ∉ s := by
  by_contra n
  have e : s = Finset.univ :=
    Finset.ext (fun x => ⟨fun _ => Finset.mem_univ _,fun _ => by_contra (fun k => n ⟨x,k⟩)⟩)
  rw [e] at z
  simp [Ink] at z

lemma spare (a c d : Ink) : ∃ b, a ≠ b ∧ b ≠ c ∧ b ≠ d := by
  have e : ({a,c,d} : Finset Ink).card < 4 := by
    have e1 := Finset.card_insert_le a ({c,d} : Finset Ink)
    have e2 := Finset.card_insert_le c ({d} : Finset Ink)
    rw [Finset.card_singleton] at e2
    omega
  obtain ⟨b,k⟩ := less_ink e
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at k
  exact ⟨b,Ne.symm k.1,k.2⟩

lemma fresh (i : a ∈ t) (j : c ∈ t) :
    ∃ b, a ≠ b ∧ b ≠ c ∧ min 4 (t.toFinset.card + 1) ≤ (insert b t.toFinset).card := by
  by_cases w : t.toFinset.card < 4
  · obtain ⟨b,n⟩ := less_ink w
    have k : b ∉ t := fun r => n (List.mem_toFinset.mpr r)
    exact ⟨b,fun g => k (g ▸ i),fun g => k (g.symm ▸ j),by
      rw [Finset.card_insert_of_notMem n];omega⟩
  obtain ⟨b,m,l,_⟩ := spare a c c
  exact ⟨b,m,l,le_trans (min_le_left _ _) ((not_lt.mp w).trans
    (Finset.card_le_card (Finset.subset_insert _ _)))⟩

def Score (t : List Ink) :=
  4 ≤ t.toFinset.card ∨ t.length + 2 ≤ 2*t.toFinset.card

lemma Score.step (q : Score t) (e : u.length ≤ t.length + 2)
    (d : u.toFinset = insert b t.toFinset)
    (s : min 4 (t.toFinset.card + 1) ≤ (insert b t.toFinset).card) : Score u := by
  unfold Score at q ⊢
  rw [d]
  omega

end Frontier

end Xinghan.Plane
