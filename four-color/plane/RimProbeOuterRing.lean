import RimProbeTriangleLace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable [NeZero n] {K S : Finset V} {v w y : V} {q : Fin n → V}

lemma ring_step_index (d : 3 ≤ n) (i : Fin n) : i.val+1 = (i+1).val ∨
    (i.val+1 = n ∧ (i+1).val = 0) := by
  have e : (1 : Fin n).val = 1 :=
    (Fin.coe_ofNat_eq_mod n 1).trans (Nat.mod_eq_of_lt (show 1 < n by omega))
  rw [Fin.val_add,e]
  by_cases t : i.val+1 = n
  · rw [t,Nat.mod_self]
    exact .inr ⟨rfl,rfl⟩
  exact .inl (Nat.mod_eq_of_lt (by omega)).symm

lemma ring_distinct (d : 3 ≤ n) (i : Fin n) : i-1 ≠ i+1 := by
  intro e
  have a : i+1+1 = i := (congrArg (·+1) e.symm).trans (sub_add_cancel _ _)
  have b := ring_step_index d i
  have c := ring_step_index d (i+1)
  rw [a] at c
  omega

lemma FullFan.forward (h : FullFan R x u) (d : 3 ≤ n) (i : Fin n) : R (u i) (u (i+1)) := by
  rcases ring_step_index d i with e|⟨a,b⟩
  · exact h.step e
  exact h.close a b

lemma FullFan.backward (h : FullFan R x u) (d : 3 ≤ n) (i : Fin n) : R (u (i-1)) (u i) := by
  have e := h.forward d (i-1)
  rwa [sub_add_cancel] at e

def outerVertex (R : V → V → Prop) (x : V) (u : Fin n → V) (i : Fin n) (v : V) :=
  bothNear R (u (i-1)) (u i) v ∧ v ≠ x

lemma outerVertex.outside (g : outerVertex R x u i v)
    (h : FullFan R x u) (d : 3 ≤ n) (z : CriticalNet R S) : ¬R x v :=
  no_mutual_edge z (h.backward d i)
    ⟨z.simple.back _ _ (h.spoke _),z.simple.back _ _ (h.spoke _)⟩ g.1

lemma FullFan.outer_ring (h : FullFan R x u) (d : 3 ≤ n) (z : MaximalNet R S) :
    ∃ q : Fin n → V, ∀ i, outerVertex R x u i (q i) := by
  have t (i) : ∃ v, outerVertex R x u i v := z.other (h.backward d i) x
  exact ⟨fun i => Classical.choose (t i),fun i => Classical.choose_spec (t i)⟩

lemma outer_next (g : ∀ i, outerVertex R x u i (q i)) (i) : R (u i) (q (i+1)) := by
  have e := (g (i+1)).1.1
  rwa [show i+1-1 = i by abel] at e

end Frontier

end Xinghan.Plane
