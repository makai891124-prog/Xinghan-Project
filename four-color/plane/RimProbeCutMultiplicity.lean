import RimProbeCutBest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

theorem MaximalNet.equal_four [Fintype V] (z : MaximalNet R S)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e) :
    (fixedRows (arcPorts R S) r).card =
      4 * (topPair (arcPorts R S) (S.card-2) r e).card := by
  have p := t.sits.1
  obtain ⟨c,d,m,h⟩ := aroundPair.two z (arcPorts.mem.mp p).1
  have l : c ∈ S := (aroundPair.mem.mp
    (show c ∈ aroundPair R S e.1.val e.2.val by simp [h])).1.1
  have k : d ∈ S := (aroundPair.mem.mp
    (show d ∈ aroundPair R S e.1.val e.2.val by simp [h])).1.1
  let u : S := ⟨c,l⟩
  let v : S := ⟨d,k⟩
  have f := hingeSlice.full (u:=u) (v:=v) z g t m h
  obtain ⟨w,y⟩ := t
  have a := missedOnly.card (missedOnly.mem.mpr y)
  rw [←a,hingeSlice.best (u:=u) (v:=v) (z.site (arcPorts.mem.mp p).1) g p h]
  exact hingeSlice.four f _

theorem MaximalNet.equal_choices [Fintype V] (z : MaximalNet R S) {j : S × S}
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (a : cutRepair (arcPorts R S) r j) :
    (topPair (arcPorts R S) (S.card-2) r e).card =
      (topPair (arcPorts R S) (S.card-2) r j).card := by
  have k := z.equal_four g t
  have l := z.equal_four g a
  omega
end Frontier

end Xinghan.Plane
