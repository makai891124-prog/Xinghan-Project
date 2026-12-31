import RimProbeEvenRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

lemma FlatPrint.same {A : Type} (p : FlatPrint R S G k) (g : D → A)
    (f : ∀ i, g (G.face i) = g i) (a : p.tag i = p.tag j) : g i = g j := by
  have t := (p.draw.region i j).mp (congrArg Subtype.val a)
  clear a
  induction t with
  | refl => rfl
  | tail _ e ih => rw [←e,f];exact ih

lemma FlatPrint.down (p : FlatPrint R S G k) (g : D → Bit)
    (f : ∀ i, g (G.face i) = g i) :
    ∃ w : S → Bool, ∀ i, cardBit (w (p.tag i)) = g i := by
  let w : S → Bool := fun v => decide (∃ j, p.tag j = v ∧ g j = 1)
  refine ⟨w,?_⟩
  intro i
  have t : (∃ j, p.tag j = p.tag i ∧ g j = 1) ↔ g i = 1 := by
    refine ⟨?_,fun m => ⟨i,rfl,m⟩⟩
    rintro ⟨j,l,m⟩
    exact (p.same g f l).symm.trans m
  simpa only [w,t] using! cardBit.one (g i)

def FlatPrint.mask (p : FlatPrint R S G k) (r : S → Bool) (i : D) : Bool :=
  decide (r (p.tag i) = r (p.tag (G.edge i)))

lemma FlatPrint.hit (p : FlatPrint R S G k) :
    p.mask r i = true ↔ r (p.tag i) = r (p.tag (G.edge i)) := decide_eq_true_iff

lemma FlatPrint.bond (p : FlatPrint R S G k) (r : S → Bool) : Both G (p.mask r) := by
  intro i
  simp [FlatPrint.mask,p.draw.flip,eq_comm]

end Frontier

end Xinghan.Plane
