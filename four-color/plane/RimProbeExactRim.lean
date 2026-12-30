import RimProbeExactCuts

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
lemma FullFan.cross_at (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = lockB) :
    (friends (crossOnly R (placeTrue x f)) (S.erase x) x).card = 3 := by
  refine Nat.le_antisymm ?_ (h.cross_three z t)
  have a : friends (crossOnly R (placeTrue x f)) (S.erase x) x ⊆
      ({p 0,p 1,p 3} : Finset V) := by
    intro v w
    obtain ⟨y,r,l⟩ := friend_mem.mp w
    obtain ⟨i,rfl⟩ := h.full _ r
    have k : (lockB i).1 = false := by
      have a : f (p i) = lockB i := congrFun t i
      simp [placeTrue,(Finset.mem_erase.mp y).1,a] at l
      exact l
    have u := (by decide : ∀ i : Fin 5, (lockB i).1 = false → i = 0 ∨ i = 1 ∨ i = 3) i k
    simp [h.inj.eq_iff,u]
  exact (Finset.card_le_card a).trans (by simp [h.inj.eq_iff])

theorem FullFan.cross_exact (h : FullFan R x p) (z : MaximalNet R S)
    (t : f ∘ p = lockB) (v : Proper (omitAt R x) f) :
    edgeEnds (crossOnly R (firstMap f)) (S.erase x) + 10 = 4 * (S.erase x).card := by
  let E := crossOnly R (placeTrue x f)
  have u : placeTrue x f = rimMinor x f q3 := by
    ext i
    by_cases r : i = x
    · simp [r,placeTrue,rimMinor]
    rw [rimMinor.off _ r]
    exact (ite_eq_right r).trans ((by decide : ∀ l : Hue, l.1 = decide (l = q2 ∨ l = q3)) (f i))
  have b := z.cut_edges (P:=placeTrue x f) (u.symm ▸ h.minor_cut z.toCriticalNet t v (.inr rfl))
  have w : x ∈ S := (z.names _ _ (h.spoke 0)).1
  have l : Neighbours E := cross_simple z.simple _
  have d := edgeEnds_insert (S:=S.erase x) l (Finset.notMem_erase x S)
  rw [Finset.insert_erase w] at d
  have m := Finset.card_erase_add_one w
  have r : (friends E (S.erase x) x).card = 3 := h.cross_at z.toCriticalNet t
  have e : edgeEnds E (S.erase x) = edgeEnds (crossOnly R (firstMap f)) (S.erase x) := by
    apply Finset.sum_congr rfl
    intro i y
    apply congrArg Finset.card
    ext j
    simp only [friend_mem,E,crossOnly,placeTrue,firstMap,ite_eq_right (Finset.mem_erase.mp y).1]
    by_cases c : j = x
    · simp [c]
    rw [ite_eq_right c]
  change edgeEnds E S + 8 = _ at b
  omega
end Frontier

end Xinghan.Plane
