import RimProbeLoadPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

def sideTax (l r t : Hue) : ℤ := if t = l ∨ t = r then 2 else 0
def edgeTax (l r t u : Hue) : ℤ :=
  if (t = l ∨ t = r) ∧ (u = l ∨ u = r) then 1 else 0

lemma tax_sites (S : Finset V) (f : V → Hue) (l r : Hue) :
    2 * ((bothSites S f l r).card : ℤ) = ∑ v ∈ S, sideTax l r (f v) := by
  have k (v) : sideTax l r (f v) = if Two f l r v then 2 else 0 := by
    unfold sideTax
    exact if_congr Iff.rfl rfl rfl
  simp only [k]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,bothSites]

theorem tax_links (R : V → V → Prop) (S : Finset V) (f : V → Hue) (l r : Hue) :
    (edgeEnds R (bothSites S f l r) : ℤ) =
      ∑ v ∈ S, ∑ w ∈ friends R S v, edgeTax l r (f v) (f w) := by
  unfold edgeEnds bothSites
  rw [Nat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have k (w) : edgeTax l r (f v) (f w) = if Two f l r v ∧ Two f l r w then 1 else 0 := by
    unfold edgeTax
    exact if_congr Iff.rfl rfl rfl
  simp only [k]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  by_cases d : Two f l r v
  · rw [ite_eq_left d]
    congr 2
    ext i
    simp only [friend_mem,Finset.mem_filter,d,true_and]
    exact ⟨fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩, fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩
  simp [d]

end Frontier

end Xinghan.Plane
