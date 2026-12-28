import FifteenContactTest

/-!
同一套记录切在第一根边的中点时，伙伴只能看到四种能力。
这一处的两份条件和分别取迹后相乘，不能沿用三边接合的配对。
-/

namespace Xinghan.Marked.Contact

def width : Kind → Int
  | .silent => -1
  | .zero => 0
  | .one (some .z) => 0
  | .one _ => 1
  | .two (some .z) => 1
  | .two _ => 2
  | .three => 2

theorem sizes (c : Kind) :
    -1 ≤ width c ∧ width c ≤ 2 ∧
    ((behavior c).base ↔ 0 ≤ width c) ∧
    ((behavior c).first .z ↔ 1 ≤ width c) ∧
    ((behavior c).second .z ↔ 2 ≤ width c) := by
  rcases c with _|_|(_|(_|_|_))|(_|(_|_|_))|_ <;>
    simp [behavior,varies,width]

variable {R S : Signal} {k : Int}

theorem width_iff (h : Law R) (non : 0 ≤ k) :
    Avoid R k .z ↔ k ≤ width (kind R) := by
  obtain ⟨_,m,u,v,w⟩ := sizes (kind R)
  rw [← total h] at u v w
  by_cases high : 2 < k
  · exact ⟨fun t => by have := edgeCeiling h t; omega,fun t => by omega⟩
  have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases e with rfl|rfl|rfl
  · exact u
  · exact v
  exact w

theorem edge_sum (h : Law R) (s : Law S) :
    Edge R S ↔ 2 ≤ width (kind R) + width (kind S) := by
  have x := (sizes (kind R)).2.1
  have y := (sizes (kind S)).2.1
  constructor
  · rintro ⟨j,p,q⟩
    have u := edgeCeiling h p
    have v := edgeCeiling s q
    have := (width_iff h (show 0 ≤ j by omega)).mp p
    have := (width_iff s (show 0 ≤ 2-j by omega)).mp q
    omega
  intro e
  refine ⟨width (kind R),?_,?_⟩
  · exact (width_iff h (by omega)).mpr (by omega)
  exact (width_iff s (by omega)).mpr (by omega)

theorem edge_detector (h : Law R) (i : Int) :
    Edge R (tester (2-i) .a) ↔ Avoid R i .z := by
  constructor
  · rintro ⟨j,⟨p,u,v⟩,⟨q,x,_⟩⟩
    by_cases w : j = i
    · subst j
      exact ⟨p,u,v⟩
    rcases x with lt|⟨eq,_⟩
    · exact lower h u (by omega) .z
    omega
  intro y
  exact ⟨i,y,.a,Or.inr ⟨rfl,rfl⟩,by decide⟩

theorem edge_exact (h : Law R) (s : Law S) :
    width (kind R) = width (kind S) ↔ ∀ T, Law T → (Edge R T ↔ Edge S T) := by
  constructor
  · intro e T g
    rw [edge_sum h g,edge_sum s g,e]
  intro t
  have u (i : Int) (non : 0 ≤ i) :
      (i ≤ width (kind R)) ↔ (i ≤ width (kind S)) := by
    rw [← width_iff h non,← width_iff s non,← edge_detector h,← edge_detector s]
    exact t _ (tester_law _ _ (Or.inl (by omega)))
  have := (sizes (kind R)).1
  have := (sizes (kind S)).1
  by_cases r : 0 ≤ width (kind R)
  · have l := (u _ r).mp (by omega)
    have q := (u _ (show 0 ≤ width (kind S) by omega)).mpr (by omega)
    omega
  have e := u 0 (by decide)
  omega

end Xinghan.Marked.Contact
