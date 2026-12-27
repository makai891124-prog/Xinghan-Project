import ThirteenPulseContact

/-! 两个点集间的带符号通量。正负号在同一对实际端点上读取。 -/

namespace Xinghan.Joint.Pulse

open Classical
open Xinghan.Joint.Stream Crossing

variable {V : Type} {E : List (V × V)} {X Y Z : V → Prop} {i j k : V}

noncomputable def between (X Y : V → Prop) (i j : V) :=
  unitOf (X i ∧ Y j) - unitOf (X j ∧ Y i)

noncomputable def flux (E : List (V × V)) (X Y : V → Prop) := total E (between X Y)

theorem turn (X Y : V → Prop) : skew (between X Y) := by
  intro a b
  unfold between
  omega

theorem reverse_flux (E : List (V × V)) (X Y : V → Prop) :
    flux E X Y + flux E Y X = 0 := by
  unfold flux
  rw [←total_add]
  apply Eq.trans _ (total_zero E)
  exact total_on fun a b _ => by simp only [between,and_comm]; omega

theorem take_pos (k : 0 < flux E X Y) : ∃ i j, X i ∧ Y j ∧ 0 < flow E i j := by
  obtain ⟨i,j,h,m⟩ := pick (turn X Y) k
  exact ⟨i,j,by unfold between unitOf at m; grind only⟩

theorem take_neg (k : flux E X Y < 0) : ∃ i j, X i ∧ Y j ∧ flow E i j < 0 := by
  have := reverse_flux E X Y
  obtain ⟨j,i,c,d,l⟩ := take_pos (show 0 < flux E Y X by omega)
  exact ⟨i,j,d,c,by rw [flow_skew E]; omega⟩

theorem keep_flow (E : List (V × V)) (h : i ≠ k) (p : j ≠ k) :
    flow (dropEnd E k) i j = flow E i j := by
  unfold flow
  rw [drop_total]
  apply total_on
  intro a b _
  unfold apart unitEdge unitOf
  grind only

end Xinghan.Joint.Pulse
