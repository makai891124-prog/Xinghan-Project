import RimProbeRiseScope

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}

def gridPick (z t : S → Hue) (y : S) (I : Finset Hue) (i : S) : Hue ⊕ Hue :=
  if i ≠ y ∧ z i ∈ I then .inl (z i) else .inr (t i)

lemma gridPick.row (a : gridPick z t y I i = .inl r) : z i = r ∧ i ≠ y := by
  unfold gridPick at a
  split at a
  · exact ⟨Sum.inl.inj a,by tauto⟩
  contradiction

lemma gridPick.col (a : gridPick z t y I i = .inr r) (d : x ≠ y) (b : z x ∈ I) :
    t i = r ∧ i ≠ x := by
  unfold gridPick at a
  split at a
  · contradiction
  next k =>
    refine ⟨Sum.inr.inj a,?_⟩
    rintro rfl
    exact k ⟨d,b⟩

/-- Use the row of one endpoint and the column of the other. -/
theorem gridPick.proper (m : Neighbours R) (q : soloPaint R z x y)
    (k : soloPaint R t x y) (b : z x ∈ I)
    (a : R i j) : gridPick z t y I i ≠ gridPick z t y I j := by
  have d : x ≠ y := fun u => m.diff _ _ q.link (congrArg Subtype.val u)
  intro h
  cases f : gridPick z t y I j with
  | inl r =>
    obtain ⟨e,u⟩ := row (h.trans f)
    obtain ⟨g,v⟩ := row f
    rcases q.all _ _ a (e.trans g.symm) with ⟨_,s⟩|⟨s,_⟩
    · exact v s
    exact u s
  | inr r =>
    obtain ⟨e,u⟩ := col (h.trans f) d b
    obtain ⟨g,v⟩ := col f d b
    rcases k.all _ _ a (e.trans g.symm) with ⟨s,_⟩|⟨_,s⟩
    · exact u s
    exact v s

end Frontier

end Xinghan.Plane
