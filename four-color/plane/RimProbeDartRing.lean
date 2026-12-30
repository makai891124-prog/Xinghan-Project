import RimProbeSkip

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

structure Lap (f : D → D) (x : D) (n : ℕ) : Prop where
  pos : 0 < n
  closes : f^[n] x = x
  first : ∀ i, 0 < i → f^[i] x = x → n ≤ i

variable {f : D → D} {m n : ℕ}

theorem first_lap [Fintype D] (h : Injective f) (x : D) : ∃ n, Lap f x n := by
  obtain ⟨i,e⟩ := fconnect_iff_iterate.mp (fconnect_sym h _ _ (fconnect1 f x))
  have q : ∃ n, 0 < n ∧ f^[n] x = x :=
    ⟨i+1,Nat.succ_pos _,by rw [Function.iterate_succ_apply];exact e⟩
  exact ⟨Nat.find q,(Nat.find_spec q).1,(Nat.find_spec q).2,fun _ a b => Nat.find_min' q ⟨a,b⟩⟩

lemma Lap.distinct (r : Lap f x n) (h : Injective f) {i j : ℕ}
    (t : i < j) (s : j < n) : f^[i] x ≠ f^[j] x := by
  intro eq
  have k : f^[i] x = f^[i] (f^[j-i] x) := by
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le t.le]
    exact eq
  have v := r.first (j-i) (by omega) ((h.iterate i) k).symm
  omega

lemma Lap.wrap (r : Lap f x n) (k : ℕ) :
    ∃ i : Fin n, f^[i.val] x = f^[k] x := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases q : k < n
    · exact ⟨⟨k,q⟩,rfl⟩
    have p := r.pos
    obtain ⟨i,v⟩ := ih (k-n) (by omega)
    refine ⟨i,v.trans ?_⟩
    calc
      f^[k-n] x = f^[k-n] (f^[n] x) := by rw [r.closes]
      _ = f^[k] x := by rw [←Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]

lemma Lap.full (r : Lap f x n) (t : fconnect f x i) :
    ∃ j : Fin n, f^[j.val] x = i := by
  obtain ⟨k,rfl⟩ := fconnect_iff_iterate.mp t
  exact r.wrap k

end Frontier

end Xinghan.Plane
