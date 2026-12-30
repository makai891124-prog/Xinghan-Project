import LevelDouble

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Kempe (Link Two Adj Noncrossing switchAt)
variable {a b c d j : V} {m n u v w : Hue} {F : Tables V} {f : V → Hue}
variable {g y : V → Hue} {l t : ℕ}

variable [Fintype V]

lemma bound_moves (r : ArcFour R a c d b) (p : Kempe.Proper R f)
    (k : ℕ) (few : (levelEqual R a c d b f (3*k+1)).card < 2^k) :
    ∃ g, MovesAt R a c d b f (3*k) g ∧ hasPair R a b g := by
  by_contra no
  exact (not_le_of_gt few) (level_exponential r p k (fun _ t h => no ⟨_,t,h⟩))

/-- Linear bound on the number of Kempe exchanges, with both middle
    colours fixed. The search for a sequence need not be linear time. -/
theorem short_connection (r : ArcFour R a c d b) (p : Kempe.Proper R f) :
    ∃ g, MovesAt R a c d b f (6 * Fintype.card V + 3) g ∧
      Kempe.Proper R g ∧ g c = f c ∧ g d = f d ∧ hasPair R a b g := by
  let k := 2 * Fintype.card V + 1
  have size : Fintype.card (V → Hue) = 2^(2 * Fintype.card V) := by
    rw [Fintype.card_fun,pow_mul,show Fintype.card Hue = 2^2 by decide]
  have room : Fintype.card (V → Hue) < 2^k := by
    rw [size,show k = 2 * Fintype.card V + 1 from rfl,pow_succ]
    have n : 0 < 2^(2 * Fintype.card V) := Nat.pow_pos (by decide)
    omega
  obtain ⟨g,h,t⟩ := bound_moves r p k (lt_of_le_of_lt (Finset.card_le_univ _) room)
  have e : 3*k = 6 * Fintype.card V + 3 := by dsimp [k];omega
  obtain ⟨q,s,u⟩ := h.valid p
  exact ⟨g,e ▸ h,q,s,u,t⟩


end Xinghan.Plane
