import FifteenMeetingHeal

/-!
给定第一次二分和一个改动地点，检查去点后的居中分量与新邻点的相容性。这是该次改动可行的充要条件，同一块内遇到相反要求时翻转整块也无效。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}
variable {u : S}

open Classical

theorem agree_bool {a b c : Bool} (h : a≠b) (k : a≠c) : b=c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem outside_good (h : Alternates G (sides (toggle p u)) r) : Good G p u r :=
  fun _ _ e => h _ _ (kept e)

theorem must (z : Good G p u q) (h : Alternates G (sides (toggle p u)) r) :
    Compatible G p u q := by
  intro a b e k t
  have a0 := h _ _ ((retied e.1).mpr e)
  have b0 := h _ _ ((retied k.1).mpr k)
  exact (zero _ _).mp ((separation z (outside_good h) t).trans ((zero _ _).mpr (agree_bool a0 b0)))

theorem surgery (t : Good G p u q) :
    (∃ r, Alternates G (sides (toggle p u)) r) ↔ Compatible G p u q :=
  ⟨fun ⟨_,h⟩ => must t h,fun h => ⟨_,healed t h⟩⟩

theorem look (G : Graph S) (p : S → Bool) (u : S) :
    (∃ r, Alternates G (sides (toggle p u)) r) ↔
    ∃ q, Good G p u q ∧ Compatible G p u q := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,outside_good h,must (outside_good h) h⟩
  rintro ⟨q,k,h⟩
  exact (surgery k).mpr h

theorem detail (sG : Supports G s) (p : S → Bool) (u : S) :
    (∃ A, Actual G (sides (toggle p u)) A) ↔
    ∃ q, Good G p u q ∧ Compatible G p u q := by
  rw [exact sG,← look]
  exact and_iff_right ⟨toggle p u,fun _ _ _ => rfl⟩

theorem patch_wheel {c : S} (rim : Rim G c s) (l : s.length=5)
    (z : Good G p u q) (m : Compatible G p u q) : DoubleUse G c :=
  (double_iff rim l).mpr ⟨_,legal (v := sides (toggle p u))
    (p := toggle p u) ⟨fun _ _ _ => rfl,healed z m⟩⟩

theorem patch_dots (s : List S) (r : Eliminate.validFaces G fs)
    (z : Good G p u q) (m : Compatible G p u q) :
    ∃ d, build (dual s fs) = some d ∧ Z (names (dual s fs)) (dual s fs) d = 1 := by
  have h := legal (v := sides (toggle p u)) (p := toggle p u)
    ⟨fun _ _ _ => rfl,healed z m⟩
  obtain ⟨d,t⟩ := (build_iff _).mpr ⟨_,into_dual s r h⟩
  exact ⟨d,t,build_sound _ t⟩

end Xinghan.Marked.Meeting
