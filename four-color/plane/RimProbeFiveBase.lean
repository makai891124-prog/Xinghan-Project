import RimProbeJointSite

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

def fiveBase (x : V) (p q : Fin 5 → V) (s : Fin 5) : Finset V :=
  {q s,q (s+1),x,p (s-1),p (s+1)}

lemma joint_next (g : ∀ i, JointAt p R x i (q i)) (s : Fin 5) : R (p s) (q (s+1)) := by
  have a := (g (s+1)).1.1
  rwa [(show ∀ i : Fin 5, i+1-1 = i by decide) s] at a

lemma base_mem :
    v ∈ fiveBase x p q s ↔
    v = q s ∨ v = q (s+1) ∨ v = x ∨ v = p (s-1) ∨ v = p (s+1) := by
  simp only [fiveBase,Finset.mem_insert,Finset.mem_singleton]

lemma base_in (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (s : Fin 5) : fiveBase x p q s ⊆ friends R S (p s) := by
  intro v k
  have e : R (p s) v := by
    rcases base_mem.mp k with rfl|rfl|rfl|rfl|rfl
    · exact (g _).1.2
    · exact joint_next g s
    · exact z.simple.back _ _ (h.spoke s)
    · exact z.simple.back _ _ (h.prev_five s)
    · exact h.next_five s
  exact friend_mem.mpr ⟨(z.names _ _ e).2,e⟩

variable [Fintype V]

lemma base_card (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (s : Fin 5) : (fiveBase x p q s).card = 5 := by
  let W : Finset V := {x,p (s-1),p (s+1)}
  have sub : W ⊆ petalSet x p := by
    intro v k
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · exact petal_mem.mpr (.inl rfl)
    · exact petals_have _ _ _
    · exact petals_have _ _ _
  have t : W.card = 3 := Finset.card_eq_three.mpr
    ⟨x,p (s-1),p (s+1),z.simple.diff _ _ (h.spoke _),z.simple.diff _ _ (h.spoke _),
     h.inj.ne ((show ∀ i : Fin 5, i-1 ≠ i+1 by decide) s),rfl⟩
  have l (i : Fin 5) : q i ∉ W := fun m => (g i).far h z.toCriticalNet (sub m)
  have m : q s ∉ insert (q (s+1)) W := mt Finset.mem_insert.mp (not_or.mpr
    ⟨(joint_unique h z g).ne ((show ∀ i : Fin 5, i ≠ i+1 by decide) s),l s⟩)
  change (insert (q s) (insert (q (s+1)) W)).card = 5
  rw [Finset.card_insert_of_notMem m,Finset.card_insert_of_notMem (l _),t]

end Frontier

end Xinghan.Plane
