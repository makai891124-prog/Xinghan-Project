import RimProbeCutLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {a₁ b₁ c₁ d₁ e₁ : V}

theorem MaximalNet.safe_contraction [Fintype V] (z : MaximalNet R S) (e : R v w)
    (m : ∀ i ∈ degreeFive R S, ¬bothNear R v w i) :
    robustFive (quotientAdj R (fuse v w)) (S.erase v) := by
  intro K h k c
  obtain ⟨J,p,q,u⟩ := pull_fused z.toCriticalNet e c
  rcases u with a|⟨a,b,f⟩
  · exact z.five_connected p ((Finset.card_le_card a).trans k) q
  have n : v ∉ K := fun t => (Finset.mem_erase.mp (h t)).1 rfl
  have d := Finset.card_le_card f
  rw [Finset.card_insert_of_notMem n] at d
  exact z.no_cut_at_edge p (by omega) a b m q

def contractAt (R : V → V → Prop) (v w : V) := quotientAdj R (fuse v w)

lemma contraction_names (z : CriticalNet R S) (e : R v w) :
    CoversNames (contractAt R v w) (S.erase v) := by
  have m (i : V) (h : i ∈ S) : fuse v w i ∈ S.erase v := by
    by_cases n : i = v
    · subst i
      rw [fuse_here]
      exact Finset.mem_erase.mpr ⟨(z.simple.diff _ _ e).symm,(z.names _ _ e).2⟩
    rw [show fuse v w i = i from ite_eq_right n]
    exact Finset.mem_erase.mpr ⟨n,h⟩
  rintro _ _ ⟨_,i,j,r,rfl,rfl⟩
  exact ⟨m _ (z.names _ _ r).1,m _ (z.names _ _ r).2⟩

lemma contraction_paint (z : CriticalNet R S) (e : R v w) :
    ∃ f : V → Hue, Kempe.Proper (contractAt R v w) f :=
  palette_iff.mp (z.smaller (Finset.erase_ssubset (z.names _ _ e).1)
    (quotient_undirected z.simple _) (collapse_edge z.drawn e (z.simple.diff _ _ e))
    (contraction_names z e))

end Frontier

end Xinghan.Plane
