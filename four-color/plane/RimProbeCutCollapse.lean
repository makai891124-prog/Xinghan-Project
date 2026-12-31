import RimProbeCutTips

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

/-- An edge with a neighbourhood specified using geometry alone. -/
structure CutSite (R : V → V → Prop) (S : Finset V) (a b : V) : Prop
    extends AroundEdge R S a b where
  large : 4 ≤ S.card
  port_size : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S
  common : (friends R (friends R S a) b).card = 2

theorem MaximalNet.site [Fintype V] (z : MaximalNet R S) (e : R a b) : CutSite R S a b :=
  ⟨around_critical z.toCriticalNet e,(at_least_four z.toCriticalNet (z.names _ _ e).1).trans
    (Finset.card_le_card (show friends R S a ⊆ S from fun _ v => (friend_mem.mp v).1)),
    z.port_size,z.common e⟩

lemma CutSite.names_after (z : CutSite R S a b) (e : R a b) :
    CoversNames (contractAt R a b) (S.erase a) := by
  have m (i : V) (h : i ∈ S) : fuse a b i ∈ S.erase a := by
    by_cases n : i = a
    · subst i
      rw [fuse_here]
      exact Finset.mem_erase.mpr ⟨(z.simple.diff _ _ e).symm,(z.names _ _ e).2⟩
    rw [show fuse a b i = i from ite_eq_right n]
    exact Finset.mem_erase.mpr ⟨n,h⟩
  rintro _ _ ⟨_,i,j,r,rfl,rfl⟩
  exact ⟨m _ (z.names _ _ r).1,m _ (z.names _ _ r).2⟩

theorem shadeTips.contract (z : CutSite R S a b) (e : R a b) (h : x a = x b) :
    edgeEnds (crossOnly R x) S ≤
      edgeEnds (crossOnly (contractAt R a b) x) (S.erase a) + 2 * (shadeTips R S x a b).card := by
  let T := (S.erase a).erase b
  let U := crossOnly R x
  let W := crossOnly (contractAt R a b) x
  have n := z.simple.diff _ _ e
  obtain ⟨l,k⟩ := z.names _ _ e
  have d : a ∉ T := fun u => Finset.notMem_erase a S (Finset.mem_erase.mp u).2
  have q : b ∉ T := Finset.notMem_erase _ _
  have p : insert b T = S.erase a := Finset.insert_erase (Finset.mem_erase.mpr ⟨n.symm,k⟩)
  have f : friends U (S.erase a) a = friends U T a := by
    ext i
    simp only [T,friend_mem,Finset.mem_erase]
    refine ⟨fun w => ⟨⟨?_,w.1⟩,w.2⟩,fun w => ⟨w.1.2,w.2⟩⟩
    exact fun s => w.2.2 (s.symm ▸ h)
  have t : edgeEnds U T ≤ edgeEnds W T := by
    apply edgeEnds.smaller
    intro i u j v l
    exact ⟨fixed_edge z.simple (m:=fuse a b) (ite_eq_right (show i ≠ a from fun h => d (h ▸ u)))
      (ite_eq_right (show j ≠ a from fun h => d (h ▸ v))) l.1,l.2⟩
  have g := shadeTips.budget z.simple h T (S:=S)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) d q
  have j : Neighbours U := cross_simple z.simple x
  have m : Neighbours W := cross_simple (quotient_undirected z.simple _) x
  have r := edgeEnds_insert (S:=S.erase a) j (Finset.notMem_erase a S)
  rw [Finset.insert_erase l,f] at r
  have i := edgeEnds_insert j q
  have w := edgeEnds_insert m q
  rw [p] at i w
  change edgeEnds U S ≤ edgeEnds W (S.erase a) + _
  change (friends U T a).card + (friends U T b).card ≤
    (friends W T b).card + (shadeTips R S x a b).card at g
  omega
end Frontier

end Xinghan.Plane
