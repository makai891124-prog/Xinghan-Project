import RimProbeBoxSurface

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I J : Type} {s : I → I} {i : I} {j : Fin 5}

abbrev StripWall (I : Type) := I × (Fin 7 ⊕ BandPort)
abbrev StripFace (I : Type) := I × InSpot × Fin 3

def wallEnds (s : I → I) : StripWall I → Patched (Belt I) I × Patched (Belt I) I
  | (a,.inl k) => (.inl (beltEdge s a k).1,.inl (beltEdge s a k).2)
  | (a,.inr d) => bandEdge (beltGate s) a d

def endBase (i : I) (r : Fin 7) (b : Bool) : StripWall I × Bool := ((i,.inl r),b)

def endArm (i : I) (j : Fin 5) (r : Fin 4) (b : Bool) : StripWall I × Bool :=
  ((i,.inr (j,r)),b)

def walkRim (s : I → I) (i : I) : Fin 5 → StripWall I × Bool
  | 0 => endBase i 0 false
  | 1 => endBase i 1 false
  | 2 => endBase i 2 false
  | 3 => endBase i 3 false
  | _ => endBase (s i) 0 true

def threeDarts (a b c : J) : Fin 3 → J
  | 0 => a
  | 1 => b
  | _ => c

def walkFace (s : I → I) : StripFace I → Fin 3 → StripWall I × Bool
  | (a,none,0) => threeDarts (endBase a 3 true) (endBase a 4 false) (endBase (s a) 1 true)
  | (a,none,1) => threeDarts (endBase a 2 true) (endBase a 5 false) (endBase a 6 true)
  | (a,none,_) => threeDarts (endBase a 4 true) (endBase a 6 false) (endBase (s a) 5 true)
  | (a,some r,0) => threeDarts (walkRim s a r) (endArm a r 1 true) (endArm a r 0 false)
  | (a,some r,1) => threeDarts (endArm a r 1 false) (endArm a (r+1) 0 true) (endArm a r 3 true)
  | (a,some r,_) => threeDarts (endArm a r 3 false) (endArm a (r+1) 2 false) (endArm a r 2 true)

def floorCode (s : I → I) := Function.uncurry (walkFace s)

lemma bandGraph.edge_type {V : Type} [Fintype I] {E : Finset (V × V)} {p : I → Fin 5 → V}
    {w} (t : w ∈ bandGraph E p) : ∃ a, liftEdge p E a = w := by
  obtain ⟨a,_,l⟩ := Finset.mem_image.mp t
  exact ⟨a,l⟩

theorem wallEnds.all [Fintype I] (s : I → I) (w) (t : w ∈ beltAssembly s) :
    ∃ i, wallEnds s i = w := by
  obtain ⟨a,rfl⟩ := bandGraph.edge_type t
  rcases a with ⟨e,u⟩|⟨i,d⟩
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp u
    exact ⟨(i,.inl j),rfl⟩
  exact ⟨(i,.inr d),rfl⟩
end Frontier

end Xinghan.Plane
