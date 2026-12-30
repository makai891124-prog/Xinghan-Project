import RimProbeArmRoot

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [Fintype V] [Fintype I]
variable {E : Finset (V × V)} {p : I → Fin 5 → V} {m : Patched V I → ℕ}

theorem bandGraph.root_floor (t : gateApart p) (v : V)
    (k : tipCount (bandGraph E p).toList m % 2 = 1) :
    Fintype.card I + 3 ≤ ∑ u, m u := by
  obtain ⟨q,_,u,a⟩ := tipCount.root (.inl v) k
  have h := bandGraph.floor t a
  have r : threeHere q (.inl v) (.inl v) ≤ ∑ i, outsideDots (threeHere q (.inl v)) i :=
    Finset.single_le_sum (f:=outsideDots (threeHere q (.inl v)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [threeHere.at_root] at r
  rw [threeHere.total] at h
  omega

theorem aroundBelt.cost (n : ℕ) (w : necklace n → ℕ)
    (g : tipCount (aroundBelt n).toList w % 2 = 1) :
    beltNeed (n+3) ≤ (∑ i, w i) := by
  obtain ⟨t,_⟩ := aroundBelt.unbounded n
  obtain ⟨j,r,_⟩ := tipCount.layer t g
  have a := bandGraph.root_floor (E:=beltBase (fun i : Fin (n+3) => i+1))
    (m:=w) (beltGate.apart (fun i : Fin (n+3) => i+1)) northPeg g
  rw [Fintype.card_fin] at a
  unfold beltNeed
  rw [r]
  omega
end Frontier

end Xinghan.Plane
