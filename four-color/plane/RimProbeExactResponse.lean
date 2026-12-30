import RimProbeExactSite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}

variable {τ : Bool}

def site (v : V) (d : Hue) (f : V → Hue) : ℤ := if f v = d then 1 else 0

def siteDelta (R : V → V → Prop) (x : V) (p : Fin 5 → V) (v : V) (d : Hue) (f : V → Hue) :=
  site v d f - site v d (returnTen R x p f)

def siteScore (R : V → V → Prop) (x : V) (p : Fin 5 → V) (U : Finset (V → Hue))
    (v : V) (d : Hue) : ℤ := ∑ f ∈ U, site v d f * siteDelta R x p v d f

def signedSite (R : V → V → Prop) (x : V) (p : Fin 5 → V)
    (v : V) (f : V → Hue) : ℤ :=
  siteDelta R x p v q1 f ^ 2 + siteDelta R x p v q2 f ^ 2

lemma siteDelta.zero (R : V → V → Prop) (x : V) (p : Fin 5 → V)
    (v : V) (d : Hue) (f : V → Hue) :
    siteDelta R x p v d f = 0 ↔ (returnTen R x p f v = d ↔ f v = d) := by
  unfold siteDelta site
  split_ifs <;> simp_all

lemma signedSite.nonneg (R : V → V → Prop) (x : V) (p : Fin 5 → V)
    (v : V) (f : V → Hue) : 0 ≤ signedSite R x p v f :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem FullFan.site_score
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) (τ : Bool) (v : V) (d : Hue) :
    2 * siteScore R x p (shadeRows R S x p q β τ) v d =
      ∑ f ∈ shadeRows R S x p q β τ, siteDelta R x p v d f ^ 2 :=
  (h.return_cross z k β τ (site v d)).symm

theorem FullFan.site_witness
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ shadeRows R S x p q β τ) :
    ∃ v ∈ S.erase x, (∀ i, v ≠ p i ∧ v ≠ q i) ∧ 1 ≤ signedSite R x p v f := by
  have w := h.chronicle_run z.toCriticalNet k (shade_mem.mp u).1
  obtain ⟨v,t,e,d,i,l⟩ := h.deep_change z w 0
  have m : siteDelta R x p v d f ≠ 0 := mt (siteDelta.zero R x p v d f).mp l
  have j : 0 < siteDelta R x p v d f ^ 2 := sq_pos_of_ne_zero m
  refine ⟨v,t,e,?_⟩
  unfold signedSite
  rcases i with rfl|rfl
  · have a := sq_nonneg (siteDelta R x p v q2 f)
    omega
  have a := sq_nonneg (siteDelta R x p v q1 f)
  omega
end Frontier

end Xinghan.Plane
