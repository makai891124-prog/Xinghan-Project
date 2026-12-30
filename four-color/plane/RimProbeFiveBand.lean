import RimProbeFiveConnected
import TreeWheelMeet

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

def pentSet (p : Fin 5 → V) := Finset.univ.image p

lemma in_pent (p : Fin 5 → V) (s) : p s ∈ pentSet p :=
  Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

structure FiveBand (R : V → V → Prop) (p : Fin 5 → V) : Prop where
  inj : Injective p
  around : ∀ i, R (p i) (p (nxt i))

lemma FiveBand.names (h : FiveBand R p) (z : CriticalNet R S) : pentSet p ⊆ S := by
  intro i m
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp m
  exact (z.names _ _ (h.around l)).1

lemma FiveBand.far (h : FiveBand R p) (b : U ⊆ S \ pentSet p) :
    FiveBand (outOf R U) p := by
  have off (i) : p i ∉ U := fun v => (Finset.mem_sdiff.mp (b v)).2 (in_pent p i)
  exact ⟨h.inj,fun i => ⟨h.around i,off _,off _⟩⟩

lemma FiveBand.rotate (h : FiveBand R p) (s : Fin 5) :
    FiveBand R (ringShift p s) := by
  refine ⟨fun i j e => add_left_cancel (h.inj e),fun i => ?_⟩
  unfold ringShift nxt
  rw [←add_assoc]
  exact h.around _

lemma FiveBand.apex (h : FiveBand R p) (a : ∀ i, R x (p i)) :
    ApexRim R x p := by
  refine ⟨h.inj,a,?_,?_⟩
  · have e : ∀ i j : Fin 5, i.val + 1 = j.val → nxt i = j := by decide
    intro i j b
    rw [← e _ _ b]
    exact h.around _
  intro i j b c
  rw [show i = 4 by omega,show j = 0 by omega]
  exact h.around 4

variable [Fintype V]

lemma FiveBand.tight (h : FiveBand R p) (z : MaximalNet R S) :
    exactFence R S (pentSet p) := by
  intro J sub
  have k : (pentSet p).card = 5 := by
    rw [pentSet,Finset.card_image_of_injective _ h.inj, Finset.card_univ,Fintype.card_fin]
  have d := Finset.card_lt_card sub
  exact z.five_connected (sub.1.trans (h.names z.toCriticalNet)) (by omega)

end Frontier

end Xinghan.Plane
