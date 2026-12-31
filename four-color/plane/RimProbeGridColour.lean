import RimProbeGridOuter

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

/-- Start at any ray of a fan. Offset n returns to the same ray. -/
def rimOffset (i : Fin n) (k : ℕ) : Fin n :=
  if a : i.val + k < n then ⟨i.val+k,a⟩ else
    if b : k ≤ n then ⟨i.val+k-n,by omega⟩ else i

lemma rimOffset.val (i : Fin n) {k : ℕ} (h : k ≤ n) :
    (rimOffset i k).val = if i.val + k < n then i.val+k else i.val+k-n := by
  unfold rimOffset
  split <;> simp [*]

lemma rimOffset.zero (i : Fin n) : rimOffset i 0 = i := by
  ext
  rw [val i (Nat.zero_le _)]
  split <;> omega

lemma rimOffset.last (i : Fin n) : rimOffset i n = i := by
  ext
  rw [val i le_rfl]
  split <;> omega

lemma rimOffset.separate (i : Fin n) {k j : ℕ} (h : k < n) (l : j < n) (d : k ≠ j) :
    rimOffset i k ≠ rimOffset i j := by
  intro q
  have t := congrArg Fin.val q
  rw [val i h.le,val i l.le] at t
  split_ifs at t <;> omega

theorem ApexRim.circle_step {q : Fin n → V} (a : ApexRim R x.val q)
    (i : Fin n) {k : ℕ} (h : k < n) :
    R (q (rimOffset i k)) (q (rimOffset i (k+1))) := by
  by_cases t : i.val + k + 1 = n
  · apply a.close
    · rw [rimOffset.val i h.le]
      split <;> omega
    rw [rimOffset.val i h]
    split <;> omega
  apply a.step
  rw [rimOffset.val i h.le,rimOffset.val i h]
  split_ifs <;> omega
end Frontier

end Xinghan.Plane
