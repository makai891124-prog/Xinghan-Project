import RimProbeFoldEven

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

/-- A mark must have a witness on this whole edge, with a two-step
    waiting time at its own endpoint. No simultaneous lifts are required. -/
structure SideMark (A D : Stamp) : Prop where
  apart : ∀ i, A i → ¬D i
  touch : ∀ i, recent A i ∨ recent D i
  soon : ∀ i, A i → A (i+3) ∨ recent D (i+1)
  late : ∀ i, A i → A (i+3) ∨ A (i+4) ∨ recent D (i+2)

structure MarkTriangle (A D W : Stamp) : Prop where
  ab : SideMark A D
  ba : SideMark D A
  ac : SideMark A W
  ca : SideMark W A
  bc : SideMark D W
  cb : SideMark W D

lemma MarkTriangle.swap (d : MarkTriangle A D W) : MarkTriangle D A W :=
  ⟨d.ba,d.ab,d.bc,d.cb,d.ac,d.ca⟩

lemma recent.none (k : ¬A i) (l : ¬A (i+1)) (m : ¬A (i+2)) : ¬recent A i :=
  fun h => h.elim k (fun e => e.elim l m)

theorem MarkTriangle.free (d : MarkTriangle A D W) : noRunThree A := by
  intro i a b c
  exact (d.bc.touch i).elim (recent.none (d.ab.apart _ a) (d.ab.apart _ b) (d.ab.apart _ c))
    (recent.none (d.ac.apart _ a) (d.ac.apart _ b) (d.ac.apart _ c))

lemma plusThree (i : Time) : i+1+2 = i+3 := (by decide : ∀ i : Time, i+1+2 = i+3) i
lemma plusStep (i : Time) : i+2+1 = i+3 := (by decide : ∀ i : Time, i+2+1 = i+3) i
lemma plusFour (i : Time) : i+2+2 = i+4 := (by decide : ∀ i : Time, i+2+2 = i+4) i
end Frontier

end Xinghan.Plane
