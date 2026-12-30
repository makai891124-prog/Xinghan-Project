import RimProbeEvenBranch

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
lemma branchLoad.minimal (z : CriticalNet R S) (x : V) (f g : V → Hue) :
    let w := branchLoad R S (lostTwo (S.erase x) f g)
    (w = 0 ∧ lostTwo (S.erase x) f g = ∅) ∨ (3 ≤ w ∧ (lostTwo (S.erase x) f g).Nonempty) := by
  let t := lostTwo (S.erase x) f g
  have v : (∑ _i ∈ t, (3:ℤ)) ≤ branchLoad R S t := by
    apply Finset.sum_le_sum
    intro i e
    have w := at_least_five z (Finset.mem_erase.mp (Finset.mem_filter.mp e).1).2
    omega
  simp only [Finset.sum_const,nsmul_eq_mul] at v
  rcases t.eq_empty_or_nonempty with a|a
  · left
    change branchLoad R S t = 0 ∧ t = ∅
    simp [a,branchLoad]
  · right
    refine ⟨?_,a⟩
    have w := Finset.card_pos.mpr a
    change 3 ≤ branchLoad R S t
    omega

theorem FullFan.five_both
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    (lostTwo (S.erase x) (B n) (B (n+5))).Nonempty ∧
    (lostTwo (S.erase x) (B (n+5)) (B n)).Nonempty := by
  have a := h.branch_five z k c d b n
  rcases branchLoad.minimal z.toCriticalNet x (B n) (B (n+5)) with ⟨u,_⟩|⟨u,v⟩ <;>
    rcases branchLoad.minimal z.toCriticalNet x (B (n+5)) (B n) with ⟨w,_⟩|⟨w,r⟩
  all_goals first | exact ⟨v,r⟩ | split_ifs at a <;> omega

theorem FullFan.five_primitive
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) (m : ℤ)
    (l : ∀ v ∈ lostTwo (S.erase x) (B n) (B (n+5)), m ∣ (friends R S v).card - (2:ℤ))
    (u : ∀ v ∈ lostTwo (S.erase x) (B (n+5)) (B n), m ∣ (friends R S v).card - (2:ℤ)) :
    m ∣ (1:ℤ) := by
  have a : m ∣ branchLoad R S (lostTwo (S.erase x) (B n) (B (n+5))) -
      branchLoad R S (lostTwo (S.erase x) (B (n+5)) (B n)) :=
    dvd_sub (Finset.dvd_sum l) (Finset.dvd_sum u)
  rw [h.branch_five z k c d b n] at a
  split_ifs at a <;> simpa using a

theorem FullFan.equal_moved
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) {u v : V}
    (l : lostTwo (S.erase x) (B n) (B (n+10)) = {u})
    (r : lostTwo (S.erase x) (B (n+10)) (B n) = {v}) :
    (friends R S u).card = (friends R S v).card := by
  simpa [branchLoad,l,r] using h.branch_sync z k c d b n
end Frontier

end Xinghan.Plane
