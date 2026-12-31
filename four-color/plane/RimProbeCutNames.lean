import RimProbeCutOpposite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

def fillBit (x : S → Bool) (i : V) := if h : i ∈ S then x ⟨i,h⟩ else false

lemma fillBit.value (x : S → Bool) (i : S) : fillBit x i.val = x i := by
  simp [fillBit]

lemma fillBit.on (x : S → Bool) : (fun i : S => fillBit x i.val) = x :=
  funext (fillBit.value x)

lemma singleError.restrict (n : Neighbours R)
    {e : S × S} (p : e ∈ arcPorts R S)
    (q : singleError (asGraph n) e.1.val e.2.val (shadeHue x y)) :
    uncovered (arcPorts R S) (fun i => x i) (fun i => y i) = {e} := by
  ext i
  rw [uncovered.mem,Finset.mem_singleton]
  constructor
  · rintro ⟨u,v,w⟩
    have t := q.2.2 i.1.val i.2.val (arcPorts.mem.mp u).1 (Prod.ext v w)
    rcases t with k|k
    · exact Prod.ext (Subtype.ext k.1) (Subtype.ext k.2)
    have a : i = e.swap := Prod.ext (Subtype.ext k.1) (Subtype.ext k.2)
    exact (arcPorts.single _ _ _ p (a ▸ u)).elim
  rintro rfl
  exact ⟨p,congrArg Prod.fst q.2.1,congrArg Prod.snd q.2.1⟩

lemma uncovered.lift (n : Neighbours R) (s : CoversNames R S)
    {e : S × S} {r t : S → Bool} (q : uncovered (arcPorts R S) r t = {e}) :
    singleError (asGraph n) e.1.val e.2.val (shadeHue (fillBit r) (fillBit t)) := by
  have k := uncovered.mem.mp (show e ∈ uncovered (arcPorts R S) r t by simp [q])
  refine ⟨(arcPorts.mem.mp k.1).1,?_,?_⟩
  · simp [shadeHue,fillBit.value,k.2.1,k.2.2]
  intro i j h l
  obtain ⟨u,v⟩ := s i j h
  let a : S := ⟨i,u⟩
  let b : S := ⟨j,v⟩
  have w : r a = r b ∧ t a = t b := by
    change shadeHue (fillBit r) (fillBit t) a.val = shadeHue (fillBit r) (fillBit t) b.val at l
    simpa [shadeHue,fillBit.value] using l
  rcases arcPorts.covers n (e:=(a,b)) (recordDots.mem.mpr h) with m|m
  · have z : (a,b) = e := Finset.mem_singleton.mp (q ▸ uncovered.mem.mpr ⟨m,w⟩)
    exact .inl ⟨congrArg (fun g => g.1.val) z,congrArg (fun g => g.2.val) z⟩
  have z : (b,a) = e := Finset.mem_singleton.mp (q ▸ uncovered.mem.mpr ⟨m,w.1.symm,w.2.symm⟩)
  exact .inr ⟨congrArg (fun g => g.2.val) z,congrArg (fun g => g.1.val) z⟩
end Frontier

end Xinghan.Plane
