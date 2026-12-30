import JoinSimultaneous

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]

variable {r t w : D → Bit}


def footprint (G : Hypermap D) (r : D → Bit) : Set (Site G) :=
  {p | ∃ x, site G x = p ∧ crosses G r x}

theorem touches (h : G.Cubic) (r : D → Bit) (x : D) :
    site G x ∈ footprint G r ↔ crosses G r x ∨ crosses G r (G.node x) ∨
      crosses G r (G.node (G.node x)) := by
  constructor
  · rintro ⟨y,e,d⟩
    have j : y ∈ Finset.univ.filter (fun y => site G y = site G x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    rw [cubic_flags h] at j
    simp only [Finset.mem_insert,Finset.mem_singleton] at j
    rcases j with rfl|rfl|rfl
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
    exact Or.inr (Or.inr d)
  rintro (p|p|p)
  · exact ⟨x,rfl,p⟩
  · exact ⟨_,same_site _ _,p⟩
  exact ⟨_,(same_site _ _).trans (same_site _ _),p⟩

lemma OddTest.endpoints (h : G.Cubic) (a : OddTest G r) (x : D) :
    r (G.edge x) = r (G.node (G.node x)) := by
  have e := a.previous (G.node (G.node x))
  rw [G.cubic_eq h] at e
  exact e

lemma OddTest.exit_forces (h : G.PlainCubic) (a : OddTest G r)
    (e : exiting G (footprint G r) x) : forces G r x := by
  have k : r (G.edge x) = r x := by
    by_contra n
    exact e.2 ⟨G.edge x,rfl,by rw [crosses,G.plain_eq h.plain]; exact Ne.symm n⟩
  have p := (touches h.cubic r x).mp e.1
  rw [a.endpoints h.cubic] at k
  unfold forces crosses
  unfold crosses at p
  rw [a.endpoints h.cubic,a.previous,a.previous,k] at p
  rw [a.previous,a.previous,k]
  rcases p with i|i|i
  · exact False.elim (i rfl)
  · exact ⟨i,i.symm⟩
  exact ⟨i.symm,i⟩

theorem OddTest.saturated (h : G.PlainCubic) (a : OddTest G r)
    (p : Perfect G M) (n : ¬ hits G M r) :
    ∀ x, exiting G (footprint G r) x → M x = true := by
  intro d e
  cases y : M d with
  | true => rfl
  | false => exact False.elim (n (veto p (a.exit_forces h e) y))

end Pairing

end Xinghan.Plane
