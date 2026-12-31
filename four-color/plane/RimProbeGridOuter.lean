import RimProbeGridVisible

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

variable {n m : ℕ} {g h : ℕ → S}

lemma nearStrip.parity (u : Neighbours R) (d : isolatedPair R z x y)
    (v : nearStrip R x y g n) (k : ℕ) (r : k ≤ n) :
    z (g k) = z (g 0) ↔ k % 2 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := d.flip u (v.site k (by omega)) (v.site (k+1) r)
      (v.site 0 (Nat.zero_le _)) (v.step k r)
    rw [a,Ne,ih (by omega)]
    omega

theorem nearStrip.pairs (u : Neighbours R) (d : isolatedPair R z x y)
    (v : nearStrip R x y g n) (w : nearStrip R x y h m)
    (k : (g 0 = h 0 ∧ g n = h m) ∨ (g 0 = h m ∧ g n = h 0)) :
    n % 2 = m % 2 := by
  have a := v.parity u d n le_rfl
  have b := w.parity u d m le_rfl
  have q : n % 2 = 0 ↔ m % 2 = 0 := by
    rw [←a,←b]
    rcases k with f|f
    · rw [f.1,f.2]
    rw [f.1,f.2,eq_comm]
  omega

theorem nearStrip.odd (u : Neighbours R) (v : nearStrip R x y g n)
    (h : g 0 = g n) (k : n % 2 = 1) : ¬∃ l, isolatedPair R l x y := by
  rintro ⟨l,d⟩
  have a := (v.parity u d n le_rfl).mp (congrArg l h.symm)
  omega
end Frontier

end Xinghan.Plane
