import RimProbeForkHalf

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


theorem CutSite.other (z : CutSite R S e.1.val e.2.val)
    (g : r ∈ shadeSet (arcPorts R S) (S.card-2))
    (t : cutRepair (arcPorts R S) r e)
    (k : aroundPair R S e.1.val e.2.val = {u.val,v.val})
    (f : joinedAcross R r e.1 u v) :
    (topPair (arcPorts R S) (S.card-2) r e).card = 0 ∨
      (fixedRows (arcPorts R S) r).card =
        2 * (topPair (arcPorts R S) (S.card-2) r e).card := by
  have p := t.sits.1
  have l := z.different (u:=u) g t (by simp [k])
  rw [hingeSlice.best (u:=u) (v:=v) z g p k]
  by_cases n : (hingeSlice (arcPorts R S) r e u v (true,true)).card = 0
  · exact .inl n
  right
  obtain ⟨y,h⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero n)
  obtain ⟨a,b⟩ := Finset.mem_filter.mp h
  rw [hingeBits,hingeBits.top] at b
  have yy : y u = y v := (by decide : ∀ i j k : Bool, i ≠ j ∧ i ≠ k → j = k) _ _ _ b
  rw [←missedOnly.card a]
  exact hingeSlice.half l fun _ s => (missedOnly.lock z.simple z.names s a f).mpr yy

def tilted (E : Finset (V × V)) (t : ℕ) [Fintype V] (x : V → Bool) (e : V × V) :=
  (fixedRows E x).card ≠ 4 * (topPair E t x e).card

end Frontier

end Xinghan.Plane
