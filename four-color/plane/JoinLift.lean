import JoinAgreed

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

variable {U : Set (Site G)}

variable {B : Finset D} {P : SimpleGraph (Site G)}


variable {h : G.Plain} {N : (steps h B).Subgraph}


def accepted (t : N.IsPerfectMatching) (x : D) : Bool :=
  decide (side G x = agreed t (site G x))

lemma accepted_iff (t : N.IsPerfectMatching) (x : D) :
    accepted t x = true ↔ side G x = agreed t (site G x) := decide_eq_true_iff

lemma accept_back (t : N.IsPerfectMatching) {x : D} (p : accepted t x = true) :
    accepted t (G.edge x) = true := by
  rw [accepted_iff] at p ⊢
  rw [same_side,←agreed_same t (use_agreed t p).2,p]

lemma accept_both (t : N.IsPerfectMatching) : Both G (accepted t) := by
  intro x
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun e => by simpa only [G.plain_eq h] using accept_back t e,accept_back t⟩

lemma at_most_one (t : N.IsPerfectMatching) (p : accepted t x = true)
    (q : accepted t y = true) (e : site G x = site G y) : x = y := by
  rw [accepted_iff] at p q
  have eq := p.trans ((congrArg (agreed t) e).trans q.symm)
  rcases two_flags h eq with d|d
  · exact d.symm
  rw [d] at e
  exact False.elim ((N.adj_sub (use_agreed t p).2).ne e)

lemma at_least_one (t : N.IsPerfectMatching) (i : Site G) :
    ∃ x, site G x = i ∧ accepted t x = true := by
  have g : agreed t i ∈ options N i := Classical.choose_spec (options_nonempty t _)
  obtain ⟨y,_,q,r,_⟩ := g
  exact ⟨y,q,(accepted_iff t y).mpr (by rw [q,r])⟩

end Pairing

end Xinghan.Plane
