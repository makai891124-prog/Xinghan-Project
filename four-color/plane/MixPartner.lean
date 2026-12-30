import MixCeiling

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

def Apart (u v : D → ℚ) := ∀ x, u x = 1 → v x = 0

lemma zero_opposite (g : Integral (net h) u) (z : idle h u U = 0)
    (r : Apart u v) : cut (net h) v U = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  split
  next t => exact r x (idle_zero g z x t)
  rfl

lemma positive_edge (r : Mixed (net h) w) :
    ∃ v, Integral (net h) v ∧ Uses w v ∧ Restrained h w v := by
  obtain ⟨I,fi,q,A,m⟩ := r
  obtain ⟨i,t,_⟩ := m.below (f := fun _ => (0:ℚ)) (a:=1) (by simp)
  exact ⟨_,m.valid _ t,m.uses t,fun _ => m.tight_on t⟩

theorem partner_iff (hp : G.PlanarBridgeless) (g : Integral (net h) u) :
    Share h u (1/3) ↔ ∃ v, Integral (net h) v ∧ Apart u v := by
  constructor
  · intro k
    obtain ⟨v,l,t,_⟩ := positive_edge k.2.2
    refine ⟨_,l,?_⟩
    intro x d
    by_contra n
    have b := t x n
    norm_num [remnant,d] at b
  rintro ⟨v,l,t⟩
  refine (full_share hp g).mpr ?_
  intro S o z
  have b := l.feasible.lower S o
  rw [zero_opposite g z t] at b
  norm_num at b

def bitsQ (M : D → Bool) (x : D) : ℚ := if M x then 1 else 0

theorem of_perfect (h : G.PlainCubic) (hp : G.PlanarBridgeless) (t : Perfect G M) :
    Integral (net h) (bitsQ M) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x
    unfold bitsQ
    split <;> norm_num
  · intro x
    exact congrArg (fun b : Bool => if b then (1:ℚ) else 0) (t.both x)
  · intro x d
    exact False.elim (no_loop h hp x d)
  · intro i
    rw [←at_site G i,local_mass]
    rcases t.one (atSite G i) with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
      norm_num [bitsQ,a,b,c]
  intro x
  unfold bitsQ
  split <;> simp

end Marginal

end Xinghan.Plane
