import JoinOddTest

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


def hits (G : Hypermap D) (M : D → Bool) (r : D → Bit) :=
  ∃ x, M x = true ∧ crosses G r x

lemma blocks_all (h : G.Plain) (M : D → Bool) :
    EvenBlocks G M ↔ ∀ r, OddTest G r → hits G M r := by
  rw [blocks_iff h,sent_iff h]
  constructor
  · intro q r o
    by_contra n
    have t : Probe G M r := by
      refine ⟨o.face,?_⟩
      intro x d
      by_contra b
      exact n ⟨x,d,b⟩
    exact o.odd (by simpa only [one_mul] using q _ t)
  intro l r t
  simp only [one_mul]
  by_contra m
  obtain ⟨x,d,k⟩ := l r ⟨t.face,m⟩
  exact k (t.gate _ d)

omit [Fintype D] in
lemma veto (p : Perfect G M) (a : forces G r x) (b : M x = false) : hits G M r := by
  rcases p.one x with v|v|v
  · exact False.elim (Bool.noConfusion (b.symm.trans v.1))
  · exact ⟨_,v.2.1,a.1⟩
  exact ⟨_,v.2.2,a.2⟩

theorem two_tests (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (a : OddTest G r) (b : OddTest G t) :
    ∃ M, Perfect G M ∧ hits G M r ∧ hits G M t := by
  obtain ⟨x,j⟩ := a.has_gate h
  obtain ⟨y,k⟩ := b.has_gate h
  have c : ({x,y} : Finset D).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨M,p,q⟩ := avoid_two h hp c
  exact ⟨M,p,veto p j (q x (by simp)),veto p k (q y (by simp))⟩

theorem two_gates (h : G.PlainCubic) (hp : G.PlanarBridgeless) (x y : D)
    (a : ∀ r, OddTest G r → forces G r x ∨ forces G r y) : G.FourColorable := by
  have c : ({x,y} : Finset D).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨M,p,q⟩ := avoid_two h hp c
  refine (mate_iff h hp.planar).mpr ⟨M,p,(blocks_all h.plain M).mpr ?_⟩
  intro r o
  rcases a r o with j|j
  · exact veto p j (q x (by simp))
  exact veto p j (q y (by simp))

end Pairing

end Xinghan.Plane
