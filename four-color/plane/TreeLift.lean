import TreeRows

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

variable {d h : Fin n → Bool} {k : ℕ → Bool} {i₁ j₁ : Bool}

variable {p' q' x' y' : Hue}

def through (n : ℕ) := ∀ T U, deg T ≤ n → deg T = deg U → shared T U

lemma tracks_caps (g : shared T U) (l : shared (fork leaf T) (beginWith leaf U))
    (r : shared (fork T leaf) (endWith leaf U)) : tracks T U := by
  intro p q x y b k w
  rcases w with rfl|rfl
  · by_cases a : y = q
    · subst y
      exact same_ends g b
    exact same_first r b k a
  by_cases a : x = p
  · subst x
    exact same_ends g b
  exact same_last l b k a

lemma projects_caps (g : deg T = deg U) (s : through (deg T + 2)) : ∀ i, projects T U i := by
  intro i
  cases i
  · refine project_zero (s _ _ ?_ ?_) <;>
      rw [around_deg,deg] <;> first | omega | rw [(add_ends U).2]; omega
  refine project_one (s _ _ ?_ ?_)
  · simp only [deg]
    omega
  rw [(add_ends _).1,(add_ends U).2,deg,deg,deg,deg]
  omega

/-- Two extra internal positions suffice to deduce all but at most
    one class of displaced endpoints back at the original size. -/
theorem two_more (g : deg T = deg U) (s : through (deg T + 2)) :
    ∃ I J, secure T U I J := by
  have l : tracks T U := by
    refine tracks_caps (s _ _ (by omega) g) (s _ _ ?_ ?_) (s _ _ ?_ ?_)
    · simp only [deg]; omega
    · rw [deg,deg,(add_ends U).1]; omega
    · simp only [deg]; omega
    · rw [deg,deg,(add_ends U).2]; omega
  refine make_bits g l (projects_caps g s) (projects_caps g.symm ?_)
  rw [←g]
  exact s

theorem tree_iff_bits : TreeGoal ↔ TwoBitsGoal :=
  ⟨fun k _ _ g => two_more g (fun l r _ => k l r),bits_suffice⟩

def PairGoal := ∀ T U, deg T = deg U →
  tracks T U ∧ (∀ i, projects T U i) ∧ (∀ j, projects U T j)

theorem pair_iff : PairGoal ↔ TreeGoal := by
  constructor
  · intro p
    apply bits_suffice
    intro T U g
    obtain ⟨l,a,b⟩ := p T U g
    exact make_bits g l a b
  intro k T U g
  obtain ⟨_,_,t⟩ := tree_iff_bits.mp k T U g
  exact ⟨fun _ _ _ _ a b w => t a b (w.imp_right Or.inl),
    projects_caps g (fun l r _ => k l r),projects_caps g.symm (fun l r _ => k l r)⟩

end Canopy

end Xinghan.Plane
