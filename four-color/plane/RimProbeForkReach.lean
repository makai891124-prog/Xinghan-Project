import RimProbeCutMultiplicity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


/-- An entire connected component in a single binary field can be switched at once. -/
def reachBit (R : V → V → Prop) (P : V → Prop) (a i : V) : Bool :=
  if connect (insideEdge R P) a i then true else false

lemma reachBit.yes : reachBit R P a i = true ↔ connect (insideEdge R P) a i := by
  simp [reachBit]

lemma reachBit.no : reachBit R P a i = false ↔ ¬ connect (insideEdge R P) a i := by
  simp [reachBit]

lemma reachBit.start (R : V → V → Prop) (P : V → Prop) (a : V) :
    reachBit R P a a = true := reachBit.yes.mpr (connect_refl _)

lemma reachBit.stay (p : P a) (k : reachBit R P a i = true) : P i := by
  have r := reachBit.yes.mp k
  induction r with
  | refl => exact p
  | tail _ e _ => exact e.2.2

lemma reachBit.off (p : P a) (q : ¬ P i) : reachBit R P a i = false :=
  Bool.eq_false_iff.mpr (fun t => q (reachBit.stay p t))

lemma reachBit.same (z : Neighbours R) (e : R i j) (h : P i ↔ P j) (p : P a) :
    reachBit R P a i = reachBit R P a j := by
  by_cases k : P i
  · have b : insideEdge R P i j := ⟨e,k,h.mp k⟩
    have f := connect_of_rel b
    unfold reachBit
    have u : connect (insideEdge R P) a i ↔ connect (insideEdge R P) a j :=
      ⟨fun g => connect_trans g f,fun g => connect_trans g (along_back z f)⟩
    simp only [u]
  rw [reachBit.off p k,reachBit.off p (mt h.mpr k)]

end Frontier

end Xinghan.Plane
