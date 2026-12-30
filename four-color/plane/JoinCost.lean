import JoinTriple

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


def usable (G : Hypermap D) (B : Finset D) (x : D) :=
  x ∉ B ∧ G.edge x ∉ B

lemma use_back (h : G.Plain) (p : usable G B x) : usable G B (G.edge x) :=
  ⟨p.2,by rw [G.plain_eq h]; exact p.1⟩

def steps (h : G.Plain) (B : Finset D) : SimpleGraph (Site G) where
  Adj i j := i ≠ j ∧ ∃ x, usable G B x ∧ site G x = i ∧ site G (G.edge x) = j
  symm := by
    constructor
    rintro i j ⟨ne,x,p,rfl,rfl⟩
    exact ⟨ne.symm,G.edge x,use_back h p,rfl,congrArg (site G) (G.plain_eq h x)⟩
  loopless := ⟨fun _ p => p.1 rfl⟩

def cost (G : Hypermap D) (U : Set (Site G)) (B : Finset D) (x : D) : ℕ :=
  (if site G (G.edge x) ∈ U then 1 else 0) +
  (if x ∈ B then 1 else 0) + if G.edge x ∈ B then 1 else 0

lemma costs_one (h : G.Plain) (A : OddPart (steps h B) U)
    (p : exiting G (members A) x) : 1 ≤ cost G U B x := by
  by_cases q : site G (G.edge x) ∈ U
  · rw [cost,ite_eq_left q]
    omega
  by_cases s : x ∈ B
  · rw [cost,ite_eq_left s]
    omega
  by_cases t : G.edge x ∈ B
  · rw [cost,ite_eq_left t]
    omega
  have ne : site G x ≠ site G (G.edge x) := by
    intro d
    exact p.2 (d ▸ (show site G x ∈ members A from p.1))
  exact False.elim (p.2 (adjacent_mem p.1 ⟨ne,x,⟨s,t⟩,rfl,rfl⟩ q))

lemma one_source (h : G.Plain) (U : Set (Site G)) (B : Finset D) (x : D) :
    (∑ A : OddPart (steps h B) U,
      if exiting G (members A) x then 1 else 0) ≤ cost G U B x := by
  by_cases o : ∃ A : OddPart (steps h B) U, exiting G (members A) x
  · obtain ⟨A,p⟩ := o
    rw [Finset.sum_eq_single_of_mem A (Finset.mem_univ _),ite_eq_left p]
    · exact costs_one h A p
    intro C _ n
    exact ite_eq_right (fun d => n (no_share d.1 p.1))
  simp only [not_exists.mp o,ite_false,Finset.sum_const_zero,Nat.zero_le]

end Pairing

end Xinghan.Plane
