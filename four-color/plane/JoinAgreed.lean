import JoinCost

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

def options (N : (steps h B).Subgraph) (i : Site G) : Set (Side G) :=
  {s | ∃ x, usable G B x ∧ site G x = i ∧ side G x = s ∧ N.Adj i (site G (G.edge x))}

lemma options_nonempty (t : N.IsPerfectMatching) (i : Site G) : (options N i).Nonempty := by
  obtain ⟨j,e,_⟩ := t.1 (t.2 i)
  obtain ⟨_,x,p,u,v⟩ := (show (steps h B).Adj i j from N.adj_sub e)
  exact ⟨side G x,x,p,u,rfl,by rw [v]; exact e⟩

lemma back_option (t : N.IsPerfectMatching) {i j : Site G} (e : N.Adj i j) :
    options N i ⊆ options N j := by
  rintro s ⟨x,p,u,v,d⟩
  have a := t.1.eq_of_adj_left d e
  exact ⟨G.edge x,use_back h p,a,(same_side G x).trans v,by rw [G.plain_eq h,u]; exact e.symm⟩

def agreed (t : N.IsPerfectMatching) (i : Site G) : Side G :=
  Classical.choose (options_nonempty t i)

lemma agreed_same (t : N.IsPerfectMatching) {i j : Site G} (e : N.Adj i j) :
    agreed t i = agreed t j := by
  have q := Set.Subset.antisymm (back_option t e) (back_option t e.symm)
  have f : ∀ (U V : Set (Side G)) (a : U.Nonempty) (b : V.Nonempty),
      U = V → Classical.choose a = Classical.choose b := by
    rintro U V a b rfl
    rfl
  exact f _ _ (options_nonempty t i) (options_nonempty t j) q

lemma use_agreed (t : N.IsPerfectMatching) (e : side G x = agreed t (site G x)) :
    usable G B x ∧ N.Adj (site G x) (site G (G.edge x)) := by
  have g : agreed t (site G x) ∈ options N (site G x) :=
    Classical.choose_spec (options_nonempty t _)
  obtain ⟨y,p,_,r,a⟩ := g
  rcases two_flags h (e.trans r.symm) with d|d
  · rw [d] at p a
    exact ⟨p,a⟩
  rw [d,G.plain_eq h] at a
  exact False.elim ((N.adj_sub a).ne rfl)

end Pairing

end Xinghan.Plane
