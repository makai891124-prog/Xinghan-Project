import ThirteenPulseFlux

/-! 余边的整数守恒。只保留与指定点集实际相邻的顶点，再从同一集合的另一侧选边。 -/

namespace Xinghan.Joint.Pulse

open Classical
open Xinghan.Joint.Stream Crossing

variable {V : Type} {E : List (V × V)} {X Y Z : V → Prop} {i j k : V}

def near (E : List (V × V)) (X Y : V → Prop) (i : V) :=
  X i ∧ ∃ j, Y j ∧ flow E i j ≠ 0

theorem keep_near (E : List (V × V)) (X Y : V → Prop) :
    flux E (near E X Y) Y = flux E X Y := by
  apply on_net (turn _ _) (turn _ _)
  intro a b p
  have q : flow E b a ≠ 0 := by rw [flow_skew E]; omega
  have l : (near E X Y a ∧ Y b) ↔ X a ∧ Y b :=
    ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,b,h.2,p⟩,h.2⟩⟩
  have r : (near E X Y b ∧ Y a) ↔ X b ∧ Y a :=
    ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,a,h.2,q⟩,h.2⟩⟩
  simp only [between,l,r]

theorem complement (E : List (V × V)) (X Y : V → Prop) :
    flux E X Y + flux E X (fun j => ¬ Y j) = out E X := by
  unfold flux out
  rw [←total_add]
  apply total_on
  intro i j _
  unfold between diff unitOf
  grind only

theorem opposite_sign (zero : ∀ K, out E K = 0) (X Y : V → Prop) :
    flux E (near E X Y) (fun j => ¬Y j) = -flux E X Y := by
  have p := complement E (near E X Y) Y
  rw [zero,keep_near] at p
  omega

theorem enter (zero : ∀ K, out E K = 0) (pos : 0 < flux E X Y) :
    ∃ i j, near E X Y i ∧ ¬Y j ∧ flow E i j < 0 := by
  apply take_neg
  rw [opposite_sign zero]
  omega

theorem leave (zero : ∀ K, out E K = 0) (pos : 0 < flux E X Y) :
    ∃ i j, near E Y X j ∧ ¬X i ∧ flow E i j < 0 := by
  have r := reverse_flux E X Y
  obtain ⟨j,i,m,n,f⟩ := take_pos (show 0 < flux E (near E Y X) (fun i => ¬X i) by
    rw [opposite_sign zero]
    omega)
  exact ⟨i,j,m,n,by rw [flow_skew E]; omega⟩

end Xinghan.Joint.Pulse
