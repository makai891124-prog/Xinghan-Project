import RimProbeJointRepair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {U : Time → V → Bool} {t : Time}

lemma even_tick (β : Fin 5 → Bool) (s : Fin 5) : ∃ n : ℕ,
    tickAt (loopTick (n+1)) = s ∧ beatAt β (loopTick (n+1)) = β := by
  match s with
  | 0 => exact ⟨9,rfl,rfl⟩
  | 1 => exact ⟨7,rfl,rfl⟩
  | 2 => exact ⟨5,rfl,rfl⟩
  | 3 => exact ⟨3,rfl,rfl⟩
  | 4 => exact ⟨1,rfl,rfl⟩

lemma fixedHue.transfer {u w : V → Hue} {l m : Hue}
    (i : sameAway x f u) (j : sameAway x g w)
    (t : fixedHue x u w l ↔ fixedHue x u w m) :
    fixedHue x f g l ↔ fixedHue x f g m := by
  have y (r) : fixedHue x f g r ↔ fixedHue x u w r := by
    unfold fixedHue
    exact forall_congr' fun v => forall_congr' fun e => by rw [i v e,j v e]
  rw [y,y,t]

lemma fixedHue.reverse (l : Hue) : fixedHue x f g l ↔ fixedHue x g f l :=
  ⟨fun a v e => (a v e).symm,fun a v e => (a v e).symm⟩

variable [Fintype V]

theorem FullFan.twin_sides

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (a : f ∈ orbitRows (holes R x) p (afterJoint q) s β)
    (b : g ∈ orbitRows (holes R x) p (afterJoint q) s β) :
    fixedHue x f g q1 ↔ fixedHue x f g q3 := by
  have l := h.joint_views z.toCriticalNet k
  have u : (orbitRows (holes R x) p (afterJoint q) 0 β).Nonempty := by
    rw [← Finset.card_pos,← Int.natCast_pos,l.mass,d]
    decide
  obtain ⟨e,r⟩ := u
  obtain ⟨B,_,m⟩ := l.run_start r x
  obtain ⟨n,v,o⟩ := even_tick β s
  have y : timed (holes R x) p (afterJoint q) β (loopTick (n+1)) =
      orbitRows (holes R x) p (afterJoint q) s β := by rw [timed,v,o]
  rw [← y] at a b
  have t := (h.same_sides z k d m c n).1.trans (h.same_sides z k d m c (n+1)).2.symm
  have i (p : V → Hue) : fixedHue x p p q1 ↔ fixedHue x p p q3 :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  rcases h.column z k d m _ a with j|j <;> rcases h.column z k d m _ b with e|e
  · exact fixedHue.transfer j e (i _)
  · apply fixedHue.transfer j e
    exact (fixedHue.reverse q1).trans (t.trans (fixedHue.reverse q3))
  · exact fixedHue.transfer j e t
  exact fixedHue.transfer j e (i _)
end Frontier

end Xinghan.Plane
