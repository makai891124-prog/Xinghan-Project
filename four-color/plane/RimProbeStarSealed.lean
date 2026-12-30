import RimProbeStarMove

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

/-- A family of actual rows on an ordered boundary. All rows use
    the four colours, including after either binary lane operation. -/
structure SealedDisk (E : Finset (V × V)) (u : I → V) (T : Tables V) : Prop where
  disk : diskOrderOn E u
  flex : Flexible E T
  full : ∀ f ∈ T, Surjective (f ∘ u)
  rename : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T

def otherArc (i j : I) (Z : I → Prop) :=
  i < j ∧ (Z = inSide i j ∨ Z = farSide i j)

omit [Fintype I] in
lemma otherArc.off {d : I} (a : otherArc i j Z) (b : twoPosts i j w)
    (e : Z d) : (w d).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  obtain ⟨m,r|r⟩ := a <;> subst Z
  · exact ((b d).mp t).elim (ne_of_gt e.1) (ne_of_lt e.2)
  rcases (b d).mp t with rfl|rfl
  · exact e.elim (lt_irrefl _) (not_lt.mpr m.le)
  exact e.elim (not_lt.mpr m.le) (lt_irrefl _)

theorem SealedDisk.move (z : SealedDisk E u T)
    (t : twoPosts i j w) (s : otherArc i j Z) (c : ¬Z k) (l : (w k).1 = false)
    (r : f ∈ T) (e : f ∘ u = w) :
    sideMove E u Z f ∈ T ∧ sideMove E u Z f ∘ u = untilAt false Z w ∧
    onStar E (u k) f (sideMove E u Z f) := by
  subst w
  have d := by_lane z.disk z.flex false (firstMap f)
  have m : f ∈ subtable false T (firstMap f) := Finset.mem_filter.mpr ⟨r,rfl⟩
  have v := batch_orbit d (D := Surjective)
    (fun g a => z.full g (Finset.mem_filter.mp a).1) m
  have j := v.sides t s.1
  have y : whole (pullDisk (sameChain E (firstMap f)) u) Z :=
    s.2.elim (fun h => h.symm ▸ j.1) (fun h => h.symm ▸ j.2)
  exact ⟨(Finset.mem_filter.mp (move_stays d y f m)).1,funext (fun v => moves_here d y f v trivial),
    star_unchanged d y (fun _ => s.off t) c l⟩

end Frontier

end Xinghan.Plane
