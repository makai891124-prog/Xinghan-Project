import JoinTest
import JoinCarry

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}


def home (G : Hypermap D) (M : D → Bool) (x : D) : D :=
  surjInv (block_surj (adj G M)) (block (adj G M) x)

lemma to_home (G : Hypermap D) (M : D → Bool) (x : D) :
    connect (adj G M) (home G M x) x :=
  (block_eq (adj_sym G M) _ _).mp (surjInv_eq (block_surj _) _)

lemma home_eq (j : connect (adj G M) x y) : home G M x = home G M y := by
  unfold home
  rw [(block_eq (adj_sym G M) _ _).mpr j]

lemma home_probe (G : Hypermap D) (M : D → Bool) (y : D) :
    Probe G M (fun x => here (home G M x) y) := by
  constructor
  · intro x
    have j : adj G M x (G.face x) := Or.inl (Or.inl rfl)
    rw [home_eq (connect_of_rel j)]
  intro x d
  have j : adj G M x (G.edge x) := Or.inl (Or.inr ⟨d,rfl⟩)
  rw [home_eq (connect_of_rel j)]

variable [Fintype D]

def pile (G : Hypermap D) (M : D → Bool) (f : D → Bit) (y : D) :=
  ∑ x, f x * here (home G M x) y

theorem concentrate (h : G.Plain) (M : D → Bool) (f : D → Bit) :
    Sent G M (fun y => f y + pile G M f y) := by
  have e : ∀ y, ∑ x, f x * here x y = f y := by
    intro y
    simp [here]
  have k := Sent.sum Finset.univ (fun x y => f x * pairAt x (home G M x) y)
    (fun x => (along h ((adj_sym G M) _ _ (to_home G M x))).mul _)
  simpa only [pairAt,mul_add,Finset.sum_add_distrib,e,pile] using k

theorem sent_iff (h : G.Plain) : Sent G M f ↔ Quiet G M f := by
  constructor
  · exact fun t _ w => t.vanish h w
  intro q
  have e : ∀ y, pile G M f y = 0 := fun y => q _ (home_probe G M y)
  simpa only [e,add_zero] using concentrate h M f

end Pairing

end Xinghan.Plane
