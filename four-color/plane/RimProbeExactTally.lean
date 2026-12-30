import RimProbeExactResponse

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

def deepSet (S : Finset V) (x : V) (p q : Fin 5 → V) :=
  (S.erase x).filter fun v => ∀ i, v ≠ p i ∧ v ≠ q i

theorem FullFan.tally_lb
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) (τ : Bool) :
    let U := shadeRows R S x p q β τ
    (U.card : ℤ) ≤ 2 * ∑ v ∈ deepSet S x p q, (siteScore R x p U v q1 + siteScore R x p U v q2) := by
  let U := shadeRows R S x p q β τ
  let W := deepSet S x p q
  have l (v : V) : 2 * (siteScore R x p U v q1 + siteScore R x p U v q2) =
      ∑ f ∈ U, signedSite R x p v f := by
    unfold signedSite U
    rw [mul_add,h.site_score z k,h.site_score z k,Finset.sum_add_distrib]
  change (U.card : ℤ) ≤ 2 * ∑ v ∈ W, _
  rw [Finset.mul_sum]
  rw [Finset.sum_congr (s₁:=W) rfl (fun v _ => l v)]
  rw [Finset.sum_comm]
  have r (f) (t : f ∈ U) : (1:ℤ) ≤ ∑ v ∈ W, signedSite R x p v f := by
    obtain ⟨v,a,u,m⟩ := h.site_witness z k t
    exact m.trans (Finset.single_le_sum (f:=fun i => signedSite R x p i f)
      (fun i _ => signedSite.nonneg _ _ _ _ _) (show v ∈ W from Finset.mem_filter.mpr ⟨a,u⟩))
  simpa using (Finset.sum_le_sum r)

theorem FullFan.tally_pos
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (m : (shadeRows R S x p q β τ).Nonempty) :
    ∃ v ∈ deepSet S x p q, ∃ d, (d = q1 ∨ d = q2) ∧
      0 < siteScore R x p (shadeRows R S x p q β τ) v d := by
  have a := h.tally_lb z k β τ
  dsimp only at a
  by_contra! r
  have l := Finset.sum_nonpos (s:=deepSet S x p q)
    (fun v t => add_nonpos (r v t q1 (.inl rfl)) (r v t q2 (.inr rfl)))
  have c := Finset.card_pos.mpr m
  omega
end Frontier

end Xinghan.Plane
