import FifteenCompassDifference

/-!
走两圈时允许两次到达使用不同的标定，负号总能变正。若每圈必须重用同一个位置的标定，任意正数圈都与一圈的条件等价。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}

variable {k : Nat}

def project (h : 0 < n) (i : Fin (k*n)) : Fin n := ⟨i.val % n,Nat.mod_lt _ h⟩

def firstLap (b : 0 < k) (i : Fin n) : Fin (k*n) :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by simpa using Nat.mul_le_mul_right n b)⟩

theorem project_step (b : 0 < k) (h : 0 < n) (i : Fin (k*n)) :
    project h (step (Nat.mul_pos b h) i) = step h (project h i) := by
  apply Fin.ext
  change ((i.val+1)%(k*n))%n = (i.val % n + 1)%n
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left n k),Nat.mod_add_mod]

theorem project_first (b : 0 < k) (h : 0 < n) (i : Fin n) :
    project h (firstLap b i) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem repeated (b : 0 < k) (h : 0 < n) (e u : Fin n → Sign) :
    IsGlobalSection (Nat.mul_pos b h) (fun i => e (project h i)) (fun i => u (project h i)) ↔
    IsGlobalSection h e u := by
  constructor
  · intro t i
    have p := t (firstLap b i)
    change u (project h (step (Nat.mul_pos b h) (firstLap b i))) =
      e (project h (firstLap b i)) * u (project h (firstLap b i)) at p
    rw [project_step b h,project_first] at p
    exact p
  intro t i
  change u (project h (step (Nat.mul_pos b h) i)) = e (project h i) * u (project h i)
  rw [project_step b h]
  exact t _

theorem common_laps (b : 0 < k) (h : 0 < n) (e : Z2Bundle n) :
    (∃ u : Fin n → Sign, IsGlobalSection (Nat.mul_pos b h)
      (fun i => e (project h i)) (fun i => u (project h i))) ↔ holonomy e = .pos := by
  rw [← mobius_section_iff_trivial_holonomy h]
  exact exists_congr fun _ => repeated b h e _

theorem cannot_share (b : 0 < k) (h : 0 < n) (p : Fin n → S)
    (x : holonomy (circuit h p w) = .neg) :
    ¬ ∃ u : S → Sign, IsGlobalSection (Nat.mul_pos b h)
      (fun i => circuit h p w (project h i)) (fun i => u (p (project h i))) := by
  rintro ⟨u,t⟩
  have bad := (common_laps b h (circuit h p w)).mp ⟨fun i => u (p i),t⟩
  rw [x] at bad
  contradiction


theorem same_site (b : 0 < k) (h : 0 < n) (p : Fin n → S) (e : Z2Bundle n) :
    (∃ u : S → Sign, IsGlobalSection (Nat.mul_pos b h)
       (fun i => e (project h i)) (fun i => u (p (project h i)))) ↔
    ∃ u : S → Sign, IsGlobalSection h e (fun i => u (p i)) :=
  exists_congr fun u => repeated b h e (fun i => u (p i))

theorem unwound (h : 0 < n) (e : Z2Bundle n) (v : holonomy e = .neg) :
    (∃ u, IsGlobalSection (by omega : 0 < 2*n) (doubleCover h e) u) ∧
    ¬ ∃ u : Fin n → Sign, IsGlobalSection (by omega : 0 < 2*n)
      (doubleCover h e) (fun i => u (project h i)) := by
  refine ⟨doubleCover_has_global_section h e,?_⟩
  intro k
  have p := (common_laps (by decide : 0 < 2) h e).mp k
  rw [v] at p
  contradiction

end Xinghan.Marked.Compass
