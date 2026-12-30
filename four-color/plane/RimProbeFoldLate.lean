import RimProbeFoldRun

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {m l : ℕ}

def passesTwo (R : V → V → Prop) (x : V) (B : ℕ → V → Hue) (n m : ℕ) :=
  ∃ a b, omitAt R x a b ∧ B n a = q2 ∧ B m b = q2

def passesThree (R : V → V → Prop) (x : V) (B : ℕ → V → Hue) (n m : ℕ) :=
  ∃ a b, omitAt R x a b ∧ B n a = q3 ∧ B m b = q3 ∧
    B (n+1) a = q2 ∧ B (m+1) b = q2 ∧ B (n+2) a = q1 ∧ B (m+2) b = q1

lemma markRun.extend (d : markRun R x B) (p : passesTwo R x B (n+1) (m+1)) :
    passesThree R x B n m := by
  obtain ⟨a,b,r,u,v⟩ := p
  exact ⟨a,b,r,(d.time n a r.1).2.mpr u,(d.time m b r.2.1).2.mpr v,u,v,
    (d.time (n+1) a r.1).1.mp u,(d.time (m+1) b r.2.1).1.mp v⟩

lemma dialRun.ten_tail {T : Tables V} (b : dialRun T p y x β B) (d : ℕ) :
    dialRun T p y x β (fromTick B (10*d)) := by
  intro i
  have g : loopTick (10*d+i) = loopTick i := by
    apply Fin.ext
    simp [loopTick,Nat.add_mod]
  refine ⟨?_,(b (10*d+i)).2⟩
  rw [←g]
  exact (b _).1

variable [Fintype V]

theorem FullFan.late_transfer
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (N : ℕ) :
    ∃ n m, N ≤ n ∧ n < m ∧ loopTick n = loopTick m ∧ passesThree R x B n m := by
  obtain ⟨a,c,r,i,j,k,u,v⟩ := h.second_overlap z (b.ten_tail (N+1))
  unfold fromTick at u v
  have w : i ≠ j := by
    rintro rfl
    exact b.mark_run.apart _ _ _ r (u.trans v.symm)
  have l := congrArg Fin.val k
  simp only [loopTick] at l
  rcases lt_or_gt_of_ne w with e|e
  · refine ⟨10*(N+1)+i-1,10*(N+1)+j-1,by omega,by omega,?_,b.mark_run.extend ?_⟩
    · apply Fin.ext; simp only [loopTick]; omega
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
    exact ⟨a,c,r,u,v⟩
  refine ⟨10*(N+1)+j-1,10*(N+1)+i-1,by omega,by omega,?_,b.mark_run.extend ?_⟩
  · apply Fin.ext; simp only [loopTick]; omega
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  exact ⟨c,a,⟨r.2.1,r.1,z.simple.back _ _ r.2.2⟩,v,u⟩
end Frontier

end Xinghan.Plane
