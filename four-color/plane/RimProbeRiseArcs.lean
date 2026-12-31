import RimProbeRiseCircle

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

/-- Minimize disagreements subject to the two marked edges and their colours.
    Neither condition is allowed to drift during the comparisons. -/
structure closestSolo (R : V → V → Prop) (z t : S → Hue) (x y u v : S) : Prop where
  fst : soloPaint R z x y
  snd : soloPaint R t u v
  small : ∀ r w, soloPaint R r x y → soloPaint R w u v → r x = z x → w u = t u →
    (edits z t).card ≤ (edits r w).card

theorem closestSolo.obtain_pair (b : soloPaint R z x y) (c : soloPaint R t u v) :
    ∃ r w, closestSolo R r w x y u v ∧ r x = z x ∧ w u = t u := by
  let Q := fun n => ∃ r w, soloPaint R r x y ∧ soloPaint R w u v ∧
    r x = z x ∧ w u = t u ∧ (edits r w).card = n
  have h : ∃ n, Q n := ⟨_,z,t,b,c,rfl,rfl,rfl⟩
  obtain ⟨r,w,p,q,a,d,k⟩ := Nat.find_spec h
  refine ⟨_,_,⟨p,q,?_⟩,a,d⟩
  intro l s f g j m
  rw [k]
  exact Nat.find_min' h ⟨l,s,f,g,j.trans a,m.trans d,rfl⟩

lemma closestSolo.swap (q : closestSolo R z t x y u v) : closestSolo R t z u v x y := by
  refine ⟨q.snd,q.fst,?_⟩
  intro l s f g j m
  rw [edits.swap z t,edits.swap s l]
  exact q.small _ _ g f m j

end Frontier

end Xinghan.Plane
