import RimProbeEvenVolume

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

omit [Fintype V] in
lemma pulse.pair_equal (u : pulse f g x) (R : V → V → Prop) (S : Finset V) :
    pairCost R (S.erase x) f q2 q3 = pairCost R (S.erase x) g q1 q2 := by
  have e : bothSites (S.erase x) f q2 q3 = bothSites (S.erase x) g q1 q2 := by
    ext i
    rw [bothSites,bothSites,Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro a
    have t := u i (Finset.mem_erase.mp a).1
    exact or_congr t.1 t.2
  rw [pairCost,pairCost,e]

theorem FullFan.vol_at
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    volTwo R (S.erase x) (B n) =
      ((S.erase x).card : ℤ) - (if rests x B n then 3 else 4) := by
  have w := volTwo.count z.simple (S.erase x) (B n) (off_pair (orbit_mem.mp (b n).1).1)
  have v := h.costs_tight z k c d b n
  have y := (h.costs_tight z k c d b (n+1)).2.1
  rw [(b n).2.pair_equal] at w
  unfold room02 at v
  split_ifs at * <;> omega

theorem FullFan.vol_same
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    volTwo R (S.erase x) (B n) = volTwo R (S.erase x) (B (n+10)) := by
  have w (m : ℕ) : rests x B (m+5) ↔ ¬rests x B m := h.five_opposite z k d b c m
  have t : rests x B (n+10) ↔ rests x B n := by rw [w (n+5),w n,not_not]
  rw [h.vol_at z k c d b n,h.vol_at z k c d b (n+10)]
  simp only [t]

theorem FullFan.vol_adjacent
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    volTwo R (S.erase x) (B n) + volTwo R (S.erase x) (B (n+1)) =
      2 * ((S.erase x).card : ℤ) - 7 := by
  rw [h.vol_at z k c d b n,h.vol_at z k c d b (n+1)]
  simp only [h.rests_alternate z k d b c n]
  split_ifs <;> omega
end Frontier

end Xinghan.Plane
