import RimProbeBoxExtend

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

abbrev InSpot := Option (Fin 5)
abbrev Patched (V I : Type) := V ⊕ (I × InSpot)
abbrev BandPort := Fin 5 × Fin 4

def branchTip (w : Fin 5 → V) (j : Fin 5) (k : Fin 4) : V ⊕ InSpot :=
  if k = 0 then .inl (w j)
  else if k = 1 then .inl (w (j+1))
  else if k = 2 then .inr none
  else .inr (some (j+1))

def setBranch (i : I) : V ⊕ InSpot → Patched V I :=
  Sum.elim Sum.inl (fun t => Sum.inr (i,t))

def bandEdge (p : I → Fin 5 → V) (i : I) (d : BandPort) : Patched V I × Patched V I :=
  (Sum.inr (i,some d.1),setBranch i (branchTip (p i) d.1 d.2))

def liftEdge (p : I → Fin 5 → V) (E : Finset (V × V)) :
    ↥E ⊕ (I × BandPort) → Patched V I × Patched V I :=
  Sum.elim (fun e => (.inl e.val.1,.inl e.val.2)) (fun h => bandEdge p h.1 h.2)

def bandGraph [Fintype I] (E : Finset (V × V)) (p : I → Fin 5 → V) :=
  Finset.univ.image (liftEdge p E)

def gateApart (p : I → Fin 5 → V) : Prop := ∀ i j, p i j ≠ p i (j+1)

lemma setBranch.inj (i : I) : Injective (setBranch (V:=V) i) := by
  rintro (a|a) (b|b) <;> simp [setBranch]

lemma branchTip.inj {w : Fin 5 → V} (j : Fin 5) (t : w j ≠ w (j+1)) :
    Injective (branchTip w j) := by
  have g (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
    (by decide : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k
  intro k l
  rcases g k with rfl | rfl | rfl | rfl <;>
    rcases g l with rfl | rfl | rfl | rfl <;> simp [branchTip,t,t.symm]
end Frontier

end Xinghan.Plane
