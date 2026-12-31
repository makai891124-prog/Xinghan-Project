import RimProbeForkRepair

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


def joinedAcross (R : V → V → Prop) (r : S → Bool) (a u v : S) : Prop :=
  connect (insideEdge R (acrossBit (fillBit r) a.val)) u.val v.val

lemma joinedAcross.back {a : S} (z : Neighbours R) (k : joinedAcross R r a u v) :
    joinedAcross R r a v u := along_back z k

theorem missedOnly.flank (z : Neighbours R) (h : w ∈ missedOnly (arcPorts R S) r e)
    (l : r e.1 ≠ r u) (f : ¬ joinedAcross R r e.1 u v) (s : Bool) :
    ∃ q ∈ missedOnly (arcPorts R S) r e, q e.1 = w e.1 ∧ q u = s ∧ q v = w v := by
  by_cases y : w u = s
  · exact ⟨w,h,rfl,y,rfl⟩
  let m := flankRow R r e.1 u
  have p : m e.1 = false :=
    reachBit.off (by simp [acrossBit,fillBit.value,l]) (fun k => k rfl)
  have g : m u = true := reachBit.start _ _ _
  have d : m v = false := reachBit.no.mpr f
  refine ⟨shadeMix m w,?_,?_,?_,?_⟩
  · rw [missedOnly.mem,(fixedRows.keep _ _ _ _).mp (flankRow.fixed z l)]
    exact missedOnly.mem.mp h
  · simp [shadeMix,p]
  · have t : ∀ a b : Bool, a ≠ b → (true ^^ a) = b := by decide
    rw [shadeMix,g]; exact t _ _ y
  simp [shadeMix,d]

end Frontier

end Xinghan.Plane
