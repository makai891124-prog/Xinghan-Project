import PeakDescent
namespace Xinghan.Stability
open PrimeStep PeakDescent
open scoped Classical
set_option maxHeartbeats 1600000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

inductive Route (m : ℕ) : ℕ → ℕ → Prop where
 | done {x : ℕ} : x < m → Route m x 0
 | step {x y d : ℕ} : (Fall x y ∨ Fall y x) → Route m y d → Route m x (d+1)

theorem access (hm : 2 < m) (h : PrimeReach x) : ∃ d, Route m x d := by
  obtain ⟨B,hb⟩ := reach_iff.mp h
  clear h
  induction hb with
  | zero => exact ⟨_,.done (by omega)⟩
  | up h _ _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.step (.inl h) k⟩
  | down h _ _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.step (.inr h) k⟩

theorem exists_level (m B x : ℕ) : ∃ d, d = B ∨ Route m x d := ⟨_,.inl rfl⟩

noncomputable def level (m B x : ℕ) : ℕ := Nat.find (exists_level m B x)

theorem level_cases (m B x : ℕ) : level m B x = B ∨ Route m x (level m B x) :=
  Nat.find_spec (exists_level m B x)

theorem level_cap (m B x : ℕ) : level m B x ≤ B :=
  Nat.find_min' (exists_level m B x) (.inl rfl)

theorem level_le (h : Route m x d) : level m B x ≤ d :=
  Nat.find_min' (exists_level m B x) (.inr h)

theorem level_zero (h : x < m) : level m B x = 0 :=
  Nat.eq_zero_of_le_zero (level_le (.done h))

theorem lip (h : Fall x y ∨ Fall y x) : level m B x ≤ level m B y + 1 := by
  rcases level_cases m B y with a|a
  · have := level_cap m B x
    omega
  exact level_le (.step h a)

theorem two (hm : 2 < m) : level m 2 m ≤ 1 ↔ Split m := by
  rw [split_iff hm]
  constructor
  · intro h
    rcases level_cases m 2 m with a|a
    · omega
    generalize level m 2 m = i at h a
    cases a with
    | done h => omega
    | step e v =>
      cases v with
      | done w =>
        rcases e with u|u
        · exact ⟨_,u⟩
        have := u.lt
        omega
      | step => omega
  rintro ⟨_,f⟩
  exact level_le (.step (.inl f) (.done f.lt))

theorem first_up (hm : 2 < m) (hs : ¬ Split m) :
    level m 3 m ≤ 2 ↔ ∃ r y, y < m ∧ Ray r m ∧ Ray r y := by
  constructor
  · intro h
    rcases level_cases m 3 m with a|a
    · omega
    generalize level m 3 m = i at h a
    cases a with
    | done h => omega
    | step e v =>
      rcases e with u|u
      · exact (hs ((split_iff hm).mpr ⟨_,u⟩)).elim
      have l := u.lt
      cases v with
      | done w => omega
      | step g w =>
        cases w with
        | done k =>
          rcases g with b|b
          · exact ⟨_,_,k,(ray_iff (by omega)).mpr u,(ray_iff (by omega)).mpr b⟩
          have := b.lt
          omega
        | step => omega
  rintro ⟨r,y,k,l,b⟩
  have t : 2 < r := by have := l.1; omega
  exact level_le (.step (.inr ((ray_iff t).mp l)) (.step (.inl ((ray_iff t).mp b)) (.done k)))

theorem missing (H : level m B x > level m B y + 2) (hr : x+3 ≤ r) (hs : y+3 ≤ r) :
    ¬ ((r+x).Prime ∧ (r-x).Prime ∧ (r+y).Prime ∧ (r-y).Prime) := by
  rintro ⟨a,b,c,f⟩
  have p := (ray_iff (b:=x) (show 2 < r by omega)).mp ⟨hr,a,b⟩
  have q := (ray_iff (b:=y) (show 2 < r by omega)).mp ⟨hs,c,f⟩
  have u := lip (m:=m) (B:=B) (Or.inr p)
  have v := lip (m:=m) (B:=B) (Or.inl q)
  omega

end Xinghan.Stability

