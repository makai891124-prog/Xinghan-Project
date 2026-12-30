import RimProbeMutual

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

lemma FullFan.next_five (h : FullFan R x p) (s : Fin 5) : R (p s) (p (s+1)) := by
  rcases (show ∀ i : Fin 5, i.val + 1 = (i+1).val ∨
      (i.val + 1 = 5 ∧ (i+1).val = 0) by decide) s with e|⟨a,b⟩
  · exact h.step e
  exact h.close a b

lemma FullFan.prev_five (h : FullFan R x p) (s : Fin 5) : R (p (s-1)) (p s) := by
  have e := h.next_five (s-1)
  rwa [sub_add_cancel] at e

lemma FullFan.center_iff (h : FullFan R x p) (i : V) : R x i ↔ ∃ s, p s = i := by
  refine ⟨h.full _,?_⟩
  rintro ⟨j,rfl⟩
  exact h.spoke j

lemma FullFan.close_by (h : FullFan R x p) (z : CriticalNet R S)
    (a : R x v) (b : R (p s) v) : v = p (s-1) ∨ v = p (s+1) :=
  resolve_mutual z (h.spoke s)
    ⟨h.spoke _,z.simple.back _ _ (h.prev_five s)⟩ ⟨h.spoke _,h.next_five s⟩
    (h.inj.ne ((show ∀ i : Fin 5, i-1 ≠ i+1 by decide) s)) ⟨a,b⟩

def JointAt (p : Fin 5 → V) (R : V → V → Prop) (x : V) (i : Fin 5) (v : V) :=
  bothNear R (p (i-1)) (p i) v ∧ v ≠ x

lemma JointAt.notInner (h : FullFan R x p) (z : CriticalNet R S) (g : JointAt p R x s v) :
    ¬R x v := no_mutual_edge z (h.prev_five s)
    ⟨z.simple.back _ _ (h.spoke _),z.simple.back _ _ (h.spoke _)⟩ g.1

lemma JointAt.far (h : FullFan R x p) (z : CriticalNet R S) (g : JointAt p R x s v) :
    v ∉ petalSet x p := by
  intro k
  exact (petal_mem.mp k).elim g.2 (fun t => g.notInner h z ((h.center_iff _).mpr t))

theorem FullFan.all_joints (h : FullFan R x p) (z : MaximalNet R S) :
    ∃ q : Fin 5 → V, ∀ i, JointAt p R x i (q i) := by
  have r (i : Fin 5) : ∃ v, JointAt p R x i v := z.other (h.prev_five i) x
  exact ⟨fun i => Classical.choose (r i),fun i => Classical.choose_spec (r i)⟩

end Frontier

end Xinghan.Plane
