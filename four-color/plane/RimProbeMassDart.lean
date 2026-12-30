import RimProbeSwingAll

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R : V → V → Prop}
variable {S : Finset V} {P : V → Bool}

def bitMass (z : Bool) : ℤ := if z then 1 else 0

def vertexMass [Fintype V] (R : V → V → Prop) (S : Finset V) (P : V → Bool) : ℤ :=
  ∑ v : V, ((friends R S v).card : ℤ) * bitMass (P v)

def faceCut (R : V → V → Prop) (P : V → Bool) : Prop :=
  ∀ a b c, R a b → R b c → R c a → ¬(P a = P b ∧ P b = P c)

def cuts (P : V → Bool) (a b : V) : ℤ := if P a = P b then 0 else 1

def together (P : V → Bool) (a b : V) : ℤ := bitMass (P a) * bitMass (P b)

variable [Fintype D]

lemma across_node (h : Drawing G k R) (F : V → V → ℤ) :
    ∑ i, F (k i) (k (G.node i)) = ∑ i, F (k (G.edge i)) (k i) := by
  apply Fintype.sum_bijective G.node
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.nodeI,rfl⟩)
  intro i
  rw [return_label h]

lemma both_even (z : CriticalNet R S) (h : Drawing G k R) (m : Economical G R)
    (P : V → Bool) : 2 ∣ ∑ i, together P (k i) (k (G.node i)) := by
  rw [across_node h]
  let num := Fintype.equivFin D
  let Y (i : D) := if num (G.edge i) < num i then together P (k (G.edge i)) (k i) else 0
  have d (i : D) : G.edge (G.edge i) = i := by
    apply no_parallel z.simple h m
    · rw [h.flip]
    rw [h.flip]
  have w (i : D) : together P (k (G.edge i)) (k i) = Y i + Y (G.edge i) := by
    have v : G.edge i ≠ i := fun e => z.simple.diff _ _ (all_live z.simple h m i)
      (congrArg k e).symm
    rcases lt_or_gt_of_ne (num.injective.ne v) with l|l
    · simp [Y,d i,l,not_lt.mpr l.le]
    simp [Y,d i,l,not_lt.mpr l.le,together,mul_comm]
  have u : ∑ i, Y (G.edge i) = ∑ i, Y i := by
    apply Fintype.sum_bijective G.edge ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩)
    intro i
    rfl
  simp only [w,Finset.sum_add_distrib,u]
  omega

lemma darts_even (z : CriticalNet R S) (h : Drawing G k R) (m : Economical G R) :
    2 ∣ (Fintype.card D : ℤ) := by
  simpa [together,bitMass] using both_even z h m (fun _ => true)

variable [Fintype V]

lemma vertexMass.count (z : CriticalNet R S) (h : Drawing G k R) (m : Economical G R)
    (P : V → Bool) : vertexMass R S P = ∑ i, bitMass (P (k i)) := by
  rw [← Finset.sum_fiberwise Finset.univ k (fun i => bitMass (P (k i)))]
  apply Finset.sum_congr rfl
  intro v _
  rw [← label_count z h m]
  simp only [← nsmul_eq_mul]
  rw [← Finset.sum_const]
  apply Finset.sum_congr rfl
  exact fun i l => by rw [(Finset.mem_filter.mp l).2]
end Frontier

end Xinghan.Plane
