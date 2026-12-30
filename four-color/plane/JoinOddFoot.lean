import JoinFootprint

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


def down (i j : Bit) := i + i*j

lemma downward : ∀ i j k : Bit,
    down i k + (down j i + down k j) =
      if k ≠ i ∨ i ≠ j ∨ j ≠ k then 1 else 0 := by decide

def dropAt (G : Hypermap D) (r : D → Bit) (x : D) := down (r x) (r (G.edge x))

lemma foot_sum (h : G.Cubic) (a : OddTest G r) (i : Site G) :
    (∑ x ∈ Finset.univ.filter (fun x => site G x = i), dropAt G r x) =
    if i ∈ footprint G r then 1 else 0 := by
  obtain ⟨x,rfl⟩ := block_surj (frel G.node) i
  change (∑ y ∈ Finset.univ.filter (fun y => site G y = site G x), dropAt G r y) =
    if site G x ∈ footprint G r then 1 else 0
  have n := (G.cubicP.mp h x (Set.mem_univ _)).2
  have k : x ≠ G.node (G.node x) := by
    intro e
    exact n ((congrArg G.node e).trans (G.cubic_eq h _))
  have t : G.node x ≠ G.node (G.node x) := fun e => n.symm (G.nodeI e)
  have z : x ∉ ({G.node x,G.node (G.node x)} : Finset D) := by simp [n.symm,k]
  rw [cubic_flags h,Finset.sum_insert z,Finset.sum_pair t,touches h]
  unfold dropAt crosses
  rw [a.endpoints h,a.previous,a.previous]
  rw [downward]
  split <;> rfl

theorem OddTest.odd_foot (h : G.PlainCubic) (a : OddTest G r) :
    Odd (footprint G r).ncard := by
  have e : (∑ x, dropAt G r x) = ((footprint G r).ncard : Bit) := by
    rw [← Finset.sum_fiberwise Finset.univ (site G) (dropAt G r)]
    simp only [foot_sum h.cubic a,Finset.sum_boole]
    rw [← Set.fintypeCard_eq_ncard (footprint G r),Fintype.card_subtype]
  have k : (∑ x, r x * r (G.edge x)) = 0 := by
    apply cancels h.plain
    intro x
    rw [G.plain_eq h.plain,mul_comm]
  simp only [dropAt,down,Finset.sum_add_distrib,k,add_zero] at e
  rw [Nat.odd_iff]
  have w := a.odd
  rw [e] at w
  have c := (show ∀ x : Bit, x ≠ 0 → x.val = 1 by decide) _ w
  rw [Fin.val_natCast] at c
  exact c

end Pairing

end Xinghan.Plane
