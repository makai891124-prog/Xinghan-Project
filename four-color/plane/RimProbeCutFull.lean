import RimProbeCutEqual

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

lemma hingeBits.hit : ∀ i j k : Bool, k = i → (k ^^ (i ^^ j)) = j := by decide

lemma hingeBits.top {i j k : Bool} :
    (i ^^ j,i ^^ k) = ((true,true):Hue) ↔ i ≠ j ∧ i ≠ k :=
  (by decide : ∀ i j k : Bool, (i ^^ j,i ^^ k) = ((true,true):Hue) ↔ i ≠ j ∧ i ≠ k) _ _ _

theorem hingeSlice.full [Fintype V] (z : MaximalNet R S)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (l : u.val ≠ v.val) (k : aroundPair R S e.1.val e.2.val = {u.val,v.val}) (s : Hue) :
    (hingeSlice (arcPorts R S) r e u v s).Nonempty := by
  have ke := t.sits.1
  obtain ⟨w,h⟩ := t
  have a := uncovered.lift z.simple z.names h
  have b : cutMaxOn R S (fillBit r) := by
    rw [cutMaxOn,fillBit.on]; exact shadeSet.mem.mp g
  obtain ⟨y,p,j,c,d⟩ := singleError.control z b a l k (w e.1 ^^ s.1) (w e.1 ^^ s.2)
  have m := singleError.restrict z.simple ke p
  rw [fillBit.on] at m
  refine ⟨fun i => y i,Finset.mem_filter.mpr ⟨missedOnly.mem.mpr m,?_⟩⟩
  rw [fillBit.value] at j
  change (y e.1.val ^^ y u.val, y e.1.val ^^ y v.val) = s
  rw [c,d]
  exact Prod.ext (hingeBits.hit _ _ _ j) (hingeBits.hit _ _ _ j)
end Frontier

end Xinghan.Plane
