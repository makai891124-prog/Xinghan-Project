import RimProbeForkGap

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


theorem fixedRows.along (z : Neighbours R) (ns : CoversNames R S)
    (k : w ∈ fixedRows (arcPorts R S) r)
    (t : connect (insideEdge R (acrossBit (fillBit r) a)) i j) :
    fillBit w i = fillBit w j := by
  induction t with
  | refl => rfl
  | @tail p q _ h ih =>
    apply ih.trans
    obtain ⟨n,b⟩ := ns _ _ h.1
    let u : S := ⟨p,n⟩
    let v : S := ⟨q,b⟩
    have f : fillBit r p = fillBit r q :=
      (by decide : ∀ a p q : Bool, a ≠ p → a ≠ q → p = q) _ _ _ h.2.1 h.2.2
    change fillBit r u.val = fillBit r v.val at f
    change fillBit w u.val = fillBit w v.val
    rw [fillBit.value, fillBit.value] at f ⊢
    by_contra d
    have no := fixedRows.mem.mp k
    have bad := Finset.eq_empty_iff_forall_notMem.mp no
    rcases arcPorts.covers z (e:=(u,v)) (recordDots.mem.mpr h.1) with g|g
    · exact bad _ (interiorCut.mem.mpr ⟨g,f,d⟩)
    exact bad _ (interiorCut.mem.mpr ⟨g,f.symm,Ne.symm d⟩)

theorem missedOnly.lock (z : Neighbours R) (ns : CoversNames R S)
    (p : w ∈ missedOnly (arcPorts R S) r e) {y : S → Bool}
    (q : y ∈ missedOnly (arcPorts R S) r e) (h : joinedAcross R r e.1 u v) :
    w u = w v ↔ y u = y v := by
  have k : shadeMix w y ∈ fixedRows (arcPorts R S) r := by
    rw [fixedRows.diff,missedOnly.mem.mp p,missedOnly.mem.mp q]
  have f := fixedRows.along z ns k h
  rw [fillBit.value,fillBit.value] at f
  exact (by decide : ∀ i j a b : Bool,
    (i ^^ a) = (j ^^ b) → (i = j ↔ a = b)) _ _ _ _ f

end Frontier

end Xinghan.Plane
