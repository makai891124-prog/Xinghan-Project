import RimProbeInterleave

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {q r : Fin 5 → V} {s t l₀ : Fin 5}

variable [Fintype V]

lemma exact_sector (z : MaximalNet R S) (h : FullFan R x p)
    (g : ∀ i, JointAt p R x i (q i)) (e : ExtraAt R x p q s (r s))
    (m : (friends R S (p s)).card = 6) (v : V) :
    R (p s) v ↔ v = x ∨ onSide p (mergeTen q r) s v := by
  have a : R (p s) v ↔ v ∈ friends R S (p s) :=
    ⟨fun t => friend_mem.mpr ⟨(z.names _ _ t).2,t⟩,fun t => (friend_mem.mp t).2⟩
  rw [a,six_exact h z g m e,Finset.mem_insert,base_mem,onSide,merge_even,merge_odd,merge_even]
  tauto

theorem build_ten (z : MaximalNet R S) (h : FullFan R x p)
    (m : ∀ i, (friends R S (p i)).card = 6) :
    ∃ u, Petals R x p u := by
  obtain ⟨q,g⟩ := h.all_joints z
  have t (i : Fin 5) : ∃ v, ExtraAt R x p q i v :=
    extra_point h z g (by rw [m];decide)
  let r := fun i => Classical.choose (t i)
  have e (i) : ExtraAt R x p q i (r i) := Classical.choose_spec (t i)
  have ne (i j) := (e i).ne_joint h z g j
  have b (i) := (e i).sides h z g (m i)
  refine ⟨mergeTen q r,h.inj,merge_injective (joint_unique h z g)
    (extra_inj h z g e) ne,?_,h.center_iff,fun i => exact_sector z h g (e i) (m i),
    fun k => merge_step b k,?_⟩
  · intro i
    obtain ⟨j,rfl|rfl⟩ := merge_position i
    · rw [merge_even]
      exact (g j).far h z.toCriticalNet
    rw [merge_odd]
    exact (e j).off
  exact (b 4).2

/-- Only degree information remains. No names of vertices on either ring are inputs. -/
theorem MaximalNet.five_exception (z : MaximalNet R S) (t : x ∈ degreeFive R S) :
    ∃ v, R x v ∧ (friends R S v).card ≠ 6 := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp t
  obtain ⟨p,h⟩ := z.fan a b
  by_contra no
  have m (i) : (friends R S (p i)).card = 6 := by
    by_contra k
    exact no ⟨_,h.spoke i,k⟩
  obtain ⟨u,v⟩ := build_ten z h m
  exact no_petals z.toCriticalNet v

end Frontier

end Xinghan.Plane
