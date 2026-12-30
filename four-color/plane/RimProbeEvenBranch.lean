import RimProbeEvenLoad

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

def lostTwo (S : Finset V) (f g : V → Hue) :=
  S.filter (fun v => f v = q2 ∧ g v ≠ q2)

def branchLoad (R : V → V → Prop) (S U : Finset V) : ℤ :=
  ∑ v ∈ U, ((friends R S v).card - (2:ℤ))

lemma lostTwo.diff (R : V → V → Prop) (S : Finset V) (f g : V → Hue) :
    branchLoad R S (lostTwo S f g) - branchLoad R S (lostTwo S g f) =
    volTwo R S f - volTwo R S g := by
  simp only [branchLoad,lostTwo,Finset.sum_filter,volTwo,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold vTwo
  by_cases a : f v = q2 <;> by_cases b : g v = q2 <;> simp [a,b]

lemma FullFan.branch_same (h : FullFan R x p) (z : CriticalNet R S)
    (u : ∀ i, f (p i) = g (p i)) :
    branchLoad R (S.erase x) (lostTwo (S.erase x) f g) =
    branchLoad R S (lostTwo (S.erase x) f g) := by
  apply Finset.sum_congr rfl
  intro v e
  have t : ¬R v x := by
    intro t
    obtain ⟨i,rfl⟩ := h.full _ (z.simple.back _ _ t)
    have w := (Finset.mem_filter.mp e).2
    exact w.2 ((u i).symm.trans w.1)
  have r : friends R (S.erase x) v = friends R S v := by
    ext y
    by_cases w : y = x
    · simp [w,t,friend_mem]
    simp [friend_mem,w]
  rw [r]

variable [Fintype V]

theorem FullFan.branch_sync
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    branchLoad R S (lostTwo (S.erase x) (B n) (B (n+10))) =
    branchLoad R S (lostTwo (S.erase x) (B (n+10)) (B n)) := by
  have l := lostTwo.diff R (S.erase x) (B n) (B (n+10))
  have t (i) := (b.ten_rim i n).1
  rw [h.vol_same z k c d b n,sub_self,h.branch_same z.toCriticalNet t,
    h.branch_same z.toCriticalNet (fun i => (t i).symm)] at l
  exact sub_eq_zero.mp l

theorem FullFan.branch_five
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    branchLoad R S (lostTwo (S.erase x) (B n) (B (n+5))) -
    branchLoad R S (lostTwo (S.erase x) (B (n+5)) (B n)) = if rests x B n then 1 else -1 := by
  have e : tickAt (loopTick (n+5)) = tickAt (loopTick n) :=
    (tick_translate n (5 : Xinghan.Ten.Time)).trans (add_zero _)
  have t (i) : B n (p i) = B (n+5) (p i) := by
    rw [vertex_at (b n).1,vertex_at (b (n+5)).1,e]
  rw [← h.branch_same z.toCriticalNet t,← h.branch_same z.toCriticalNet (fun i => (t i).symm),
    lostTwo.diff,h.vol_at z k c d b n,h.vol_at z k c d b (n+5)]
  simp only [h.five_opposite z k d b c n]
  split_ifs <;> omega
end Frontier

end Xinghan.Plane
