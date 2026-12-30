import RimProbeMassSplit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]

def oddAway (R : V → V → Prop) (S : Finset V) (x : V) (a : V) : Prop :=
  a ≠ x ∧ ¬ 2 ∣ (friends R S a).card

theorem shadeLoad.odd_site (d : Hue)
    (l : shadeLoad R S x f d % 2 ≠ shadeLoad R S x g d % 2) :
    ∃ v, oddAway R S x v ∧ ¬(f v = d ↔ g v = d) := by
  by_contra! e
  apply l
  have t : 2 ∣ shadeLoad R S x f d - shadeLoad R S x g d := by
    unfold shadeLoad
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro v _
    by_cases i : v = x
    · simp [i]
    by_cases y : 2 ∣ (friends R S v).card
    · split_ifs <;> omega
    simp [e v ⟨i,y⟩]
  omega

theorem FullFan.all_phase (h : FullFan R x p) (z : MaximalNet R S)
    (u : f ∘ p = lockB) (v : Proper (omitAt R x) f)
    (r : g ∘ p = lockB) (s : Proper (omitAt R x) g)
    (w : phaseBit R S x f ≠ phaseBit R S x g) (d : Hue) :
    shadeLoad R S x f d % 2 ≠ shadeLoad R S x g d % 2 := by
  have t : shadeLoad R S x f q2 % 2 ≠ shadeLoad R S x g q2 % 2 :=
    fun e => w (by unfold phaseBit;rw [e])
  by_cases i : d = q2
  · subst d
    exact t
  have l := h.odd_pair z u v i
  have m := h.odd_pair z r s i
  omega

theorem FullFan.odd_after_five (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) (d : Hue) :
    ∃ v, oddAway R S x v ∧ (∀ i, v ≠ p i) ∧ ¬ (B n v = d ↔ B (n+5) v = d) := by
  have l : tickAt (loopTick (n+5)) = tickAt (loopTick n) :=
    (tick_translate n (5 : Time)).trans (add_zero _)
  have e := (b (n+5)).1
  obtain ⟨a,r,_⟩ := orbit_mem.mp (b n).1
  obtain ⟨c,s,_⟩ := orbit_mem.mp e
  rw [l] at s
  have t : phaseBit R S x (B n) ≠ phaseBit R S x (B (n+5)) := by
    rw [h.phase_five z b n]
    cases phaseBit R S x (B n) <;> decide
  have w := (h.rotate_five _).all_phase z (funext r) (rim_rows.mp a) (funext s)
    (rim_rows.mp c) t d
  obtain ⟨v,i,j⟩ := shadeLoad.odd_site d w
  refine ⟨v,i,fun m f => ?_,j⟩
  subst v
  apply j
  rw [vertex_at e m,vertex_at (b n).1 m,l]
end Frontier

end Xinghan.Plane
