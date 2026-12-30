import RimProbeForkArc

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}
variable {a₁ b₁ c₁ d₁ : V}

lemma FullFan.raised (z : CriticalNet R S) (h : FullFan R x p) :
    (friends R S (p 0)).card + 1 ≤
      (friends (contractAt R x (p 0)) (S.erase x) (p 0)).card := by
  have k := Finset.card_le_card (h.new_friends z)
  let F := friends R S (p 0)
  have m : x ∈ F := friend_mem.mpr
    ⟨(z.names _ _ (h.spoke 0)).1,z.simple.back _ _ (h.spoke 0)⟩
  have no (i : Fin 5) (a : i ≠ 4) (b : i ≠ 1) : p i ∉ F.erase x := by
    intro t
    have e := (friend_mem.mp (Finset.mem_erase.mp t).2).2
    exact (h.close_by z (h.spoke i) e).elim (h.inj.ne a) (h.inj.ne b)
  have r : p 2 ∉ insert (p 3) (F.erase x) :=
    mt Finset.mem_insert.mp (not_or.mpr
      ⟨h.inj.ne (by decide),no 2 (by decide) (by decide)⟩)
  rw [Finset.card_insert_of_notMem r,
    Finset.card_insert_of_notMem (no 3 (by decide) (by decide)),Finset.card_erase_of_mem m] at k
  have t := Finset.card_pos.mpr (show F.Nonempty from ⟨_,m⟩)
  unfold F at k t
  omega

lemma FullFan.rotate_five (h : FullFan R x p) (s : Fin 5) :
    FullFan R x (ringShift p s) := by
  have z : FiveBand R p := ⟨h.inj,h.next_five⟩
  refine ⟨(z.rotate s).apex (fun i => h.spoke (s+i)),fun i e => ?_⟩
  obtain ⟨j,rfl⟩ := h.full _ e
  exact ⟨j-s,by rw [ringShift,add_comm,sub_add_cancel]⟩

def clearFlanks (R : V → V → Prop) (S : Finset V) (p : Fin 5 → V) :=
  p 4 ∉ degreeFive R S ∧ p 1 ∉ degreeFive R S

lemma FullFan.clear [Fintype V] (z : MaximalNet R S) (h : FullFan R x p)
    (m : clearFlanks R S p) :
    robustFive (contractAt R x (p 0)) (S.erase x) := by
  apply z.safe_contraction (h.spoke 0)
  intro i r a
  have d : i = p 4 ∨ i = p 1 := h.close_by z.toCriticalNet a.1 a.2
  exact d.elim (fun e => m.1 (e ▸ r)) (fun e => m.2 (e ▸ r))

end Frontier

end Xinghan.Plane
