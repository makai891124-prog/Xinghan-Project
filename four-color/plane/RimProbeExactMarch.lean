import RimProbeExactPulse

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

def signedPairs (R : V → V → Prop) (S : Finset V) (B : ℕ → V → Hue) (n m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m,
    (pairCost R S (B (n+2*i+1)) q2 q3 - pairCost R S (B (n+2*i)) q2 q3)

theorem FullFan.signed_sum (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n m : ℕ) :
    signedPairs R (S.erase x) B n m =
      volTwo R (S.erase x) (B n) - volTwo R (S.erase x) (B (n+2*m)) := by
  induction m with
  | zero => simp [signedPairs]
  | succ m ih =>
    unfold signedPairs at *
    rw [Finset.sum_range_succ, ih]
    have a := h.volume_dial z b (n+2*m)
    have t := h.volume_dial z b (n+2*m+1)
    rw [show n + 2 * (m + 1) = n+2*m+1+1 by omega]
    omega

theorem FullFan.signed_ten (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    signedPairs R (S.erase x) B n 5 =
      branchLoad R S (lostTwo (S.erase x) (B n) (B (n+10))) -
      branchLoad R S (lostTwo (S.erase x) (B (n+10)) (B n)) := by
  have s := (b (n+10)).1
  rw [loop_ten] at s
  have t (i) := (vertex_at (b n).1 i).trans (vertex_at s i).symm
  have u := lostTwo.diff R (S.erase x) (B n) (B (n+10))
  rw [h.branch_same z.toCriticalNet t,h.branch_same z.toCriticalNet (fun i => (t i).symm)] at u
  exact (h.signed_sum z b n 5).trans u.symm

theorem FullFan.signed_high (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) (a : rests x B n) :
    signedPairs R (S.erase x) B n 5 = 0 := by
  have w : lostTwo (S.erase x) (B n) (B (n+10)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨y,r,l⟩ := Finset.mem_filter.mp e
    exact l ((a i (Finset.mem_erase.mp y).1).mp r)
  have r : lostTwo (S.erase x) (B (n+10)) (B n) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i e
    obtain ⟨y,r,l⟩ := Finset.mem_filter.mp e
    exact l ((a i (Finset.mem_erase.mp y).1).mpr r)
  rw [h.signed_ten z b,w,r,sub_self]
end Frontier

end Xinghan.Plane
