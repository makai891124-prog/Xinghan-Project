import RimProbeWallSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

def gapEdges (E : Finset (V × V)) (x : V → Bool) := E.filter fun e => x e.1 = x e.2

theorem fixedRows.path : y ∈ fixedRows E x ↔
    ∀ i j, connect (viaEdges (gapEdges E x)) i j → y i = y j := by
  rw [fixedRows.mem,Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro k i j p
    induction p with
    | refl => rfl
    | @tail i j _ a ih =>
      apply ih.trans
      rcases a with s|s
      · obtain ⟨b,t⟩ := Finset.mem_filter.mp s
        by_contra n
        exact k (i,j) (interiorCut.mem.mpr ⟨b,t,n⟩)
      obtain ⟨b,t⟩ := Finset.mem_filter.mp s
      by_contra n
      exact k (j,i) (interiorCut.mem.mpr ⟨b,t,Ne.symm n⟩)
  intro k e h
  obtain ⟨a,b,c⟩ := interiorCut.mem.mp h
  exact c (k _ _ (connect_of_rel (Or.inl (Finset.mem_filter.mpr ⟨a,b⟩))))

def fixedRows.chosen (E : Finset (V × V)) (x : V → Bool) :
    (Sector (gapEdges E x) → Bool) ≃ ↥(fixedRows E x) where
  toFun g := ⟨fun v => g (sectorAt _ v),
    fixedRows.path.mpr fun _ _ e => congrArg g (Quotient.sound e)⟩
  invFun y := Quotient.lift y.val (fun _ _ k => fixedRows.path.mp y.property _ _ k)
  left_inv g := by
    funext c
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective c
    rfl
  right_inv _ := rfl

end Frontier

end Xinghan.Plane
