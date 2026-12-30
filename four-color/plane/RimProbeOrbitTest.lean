import RimProbeRigidBlocks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {D : (I → Hue) → Prop} {price : (I → Hue) → ℤ}
variable {U : Finset I} {q : Hue}

def packedOn (H : I → I → Prop) (w : I → Hue) := onlyOn H w ∧ Surjective w

theorem packed_orbit (e : DiskOrder P) (g : ∀ ⦃i j⦄, P i j → lane b (w i) = lane b (w j))
    (H : I → I → Prop) :
    BlockOrbit b P (packedOn H) w ↔
      onlyOn H w ∧ (∀ ⦃i j⦄, H i j → lane b (w i) = lane b (w j) → P i j) ∧
      ∀ c, mixedFor b P w c := by
  constructor
  · intro h
    have v : BlockOrbit b P (onlyOn H) w := ⟨e,g,fun U m => (h.kept U m).1⟩
    have t := (rigid_iff e g H).mp v
    exact ⟨t.1,t.2,(all_mixed g).mpr (fun U m => (h.kept U m).2)⟩
  rintro ⟨a,c,h⟩
  have q := (rigid_iff e g H).mpr ⟨a,c⟩
  exact ⟨e,g,fun U m => ⟨q.kept U m,(all_mixed g).mp h _ m⟩⟩

theorem missing_after_swap (z : Batch b A u (live I) T)
    (k : f ∈ T) (l : ¬mixedFor b (pullDisk A u) (f ∘ u) q) :
    ∃ g ∈ T, (∀ i, g (u i) ≠ q) ∧ lane b ∘ g = lane b ∘ f := by
  have same : ∀ ⦃i j⦄, pullDisk A u i j → lane b (f (u i)) = lane b (f (u j)) :=
    fun _ _ h => z.agree _ k h
  have y := mt (mixed_iff (w:=f ∘ u) same q).mpr l
  push Not at y
  obtain ⟨U,m,e⟩ := y
  have v := in_selections.mp m
  refine ⟨_,move_stays z v _ k,?_,funext (moves_lane _ _ _ _ _ _)⟩
  intro i
  rw [moves_here z v f i trivial]
  exact e i

end Frontier

end Xinghan.Plane
