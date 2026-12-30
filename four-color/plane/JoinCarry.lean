import JoinPulse

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}


def hop (G : Hypermap D) (M : D → Bool) (x y : D) : Prop :=
  G.face x = y ∨ (M x = true ∧ G.edge x = y)

def adj (G : Hypermap D) (M : D → Bool) (x y : D) : Prop :=
  hop G M x y ∨ hop G M y x

lemma adj_sym (G : Hypermap D) (M : D → Bool) : ConnectSym (adj G M) := by
  apply connectSym_of_rev
  exact fun _ _ h => connect_of_rel (Or.symm h)

def pairAt (x y z : D) := here x z + here y z

lemma pair_flip (x y : D) : pairAt x y = pairAt y x := by
  funext u
  exact add_comm _ _

lemma face_pair [Finite D] (G : Hypermap D) (M : D → Bool) (x : D) :
    Sent G M (pairAt x (G.face x)) := by
  refine ⟨here (G.face x),fun _ => 0,fun _ _ => rfl,?_⟩
  intro y
  simp only [pairAt,here,G.faceI.eq_iff,add_zero]
  exact add_comm _ _

variable [Fintype D]

lemma edge_pair (h : G.Plain) (m : M x = true) :
    Sent G M (pairAt x (G.edge x)) := by
  refine ⟨fun _ => 0,here x,?_,?_⟩
  · intro y d
    have n : y ≠ x := fun e => Bool.noConfusion (d.symm.trans ((congrArg M e).trans m))
    exact ite_eq_right n
  intro y
  have k : G.edge y = x ↔ y = G.edge x := by
    conv => lhs; rhs; rw [← G.plain_eq h x]
    rw [G.edgeI.eq_iff]
  simp only [pairAt,here,k,zero_add]

lemma hop_pair (h : G.Plain) (j : hop G M x y) :
    Sent G M (pairAt x y) := by
  rcases j with rfl|⟨m,rfl⟩
  · exact face_pair _ _ _
  exact edge_pair h m

theorem along (h : G.Plain) (j : connect (adj G M) x y) : Sent G M (pairAt x y) := by
  induction j with
  | refl =>
    unfold pairAt
    simp only [double]
    exact Sent.zero G M
  | @tail b c _ e ih =>
    have p : Sent G M (pairAt b c) := by
      rcases e with d|d
      · exact hop_pair h d
      rw [pair_flip]
      exact hop_pair h d
    have k := ih.add p
    have e' (a b c : Bit) : a + b + (b + c) = a + c := by
      rw [← add_assoc,add_assoc a b b,double,add_zero]
    unfold pairAt at k ⊢
    simpa only [e'] using k

end Pairing

end Xinghan.Plane
