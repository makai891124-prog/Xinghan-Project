import FifteenOriginMetric

/-!
固定共同底图和逐顶点标签，允许每次读边时重新选择任意单射。任意原点和方向下的判别，或者仅按精确的平方长度对四取余，给出相同的环路条件。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def Measures (A : S → S → Prop) (x y : S → Int) :=
  ∀ n, ∀ h : 0 < n, ∀ p : Fin n → S, Allowed A h p →
    ∀ t, Accurate h p x y t → holonomy (byLength t) = spin (low n)

def observations (h : 0 < n) (p : Fin n → S) (x y : S → Int) (i : Fin n) :=
  lengthSq x y (p i) (p (Compass.step h i))

theorem metric_iff (A : S → S → Prop) (x y : S → Int) :
    Measures A x y ↔ ParityArea A x y := by
  constructor
  · intro k n h p g
    have a : Accurate h p x y (observations h p x y) := fun _ => rfl
    have eq := k n h p g _ a
    rwa [length_area h p x y a,spin_inj] at eq
  intro k n h p g t z
  rw [length_area h p x y z,k n h p g]

def Switching (A : S → S → Prop) (c : S → Q) :=
  ∀ n, ∀ h : 0 < n, ∀ p : Fin n → S, Allowed A h p →
    ∀ t, holonomy (sensed h p c t) = spin (low n)

def still : MovingFrame := ⟨fun i => i,fun _ _ e => e⟩

theorem frame_iff (A : S → S → Prop) (x y : S → Int) :
    Switching A (parityLabel x y) ↔ ParityArea A x y := by
  constructor
  · intro k n h p g
    have eq := k n h p g (fun _ => still)
    rwa [sensor_area,spin_inj] at eq
  intro k n h p g t
  rw [sensor_area,k n h p g]

theorem four_by_measure (g : Loopless A) (u : BothWays A) :
    Four A ↔ ∃ x y, Measures A x y := by
  simp only [metric_iff,four_iff_area g u]

theorem four_by_switch (g : Loopless A) (u : BothWays A) :
    Four A ↔ ∃ c, Switching A c := by
  rw [four_iff_area g u]
  constructor
  · rintro ⟨x,y,e⟩
    exact ⟨_,(frame_iff A x y).mpr e⟩
  rintro ⟨c,e⟩
  exact ⟨horizontal c,vertical c,(frame_iff A _ _).mp (by rw [labels_back]; exact e)⟩

end Xinghan.Marked.Moving
