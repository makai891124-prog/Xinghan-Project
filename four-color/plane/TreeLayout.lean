import TreeRules

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {α : Type} {X Y Z P Q : α} {S W : List α} {E F : List (α × α)}

/-- Actual vertex positions, not just the observed colours.
    A layout records all chords of one triangulated strip. -/
inductive Layout {α : Type} : Shape → α → List α → α → List (α × α) → Prop where
  | edge (x y : α) : Layout leaf x [] y [(x,y)]
  | fork {l r : Shape} {x z y : α} {s t : List α} {e f : List (α × α)} :
      Layout l x s z e → Layout r z t y f →
      Layout (.fork l r) x (s ++ z :: t) y ((x,y) :: e ++ f)

lemma positions (k : Layout T X S Y E) : S.length = deg T := by
  induction k with
  | edge => rfl
  | fork _ _ il ir => rw [List.length_append,List.length_cons,il,ir,deg]; omega

theorem draw (T : Shape) (X Y : α) (h : S.length = deg T) : ∃ E, Layout T X S Y E := by
  induction T generalizing S X Y with
  | leaf =>
    rw [deg,List.length_eq_zero_iff] at h
    exact ⟨_,h.symm ▸ Layout.edge X Y⟩
  | fork l r il ir =>
    rw [deg] at h
    have n : (S.take (deg l)).length = deg l := by rw [List.length_take]; omega
    have d : (S.drop (deg l)).length = deg r + 1 := by rw [List.length_drop]; omega
    have e := List.take_append_drop (deg l) S
    cases v : S.drop (deg l) with
    | nil => rw [v,List.length_nil] at d; omega
    | cons z t =>
      rw [v,List.length_cons] at d
      rw [v] at e
      obtain ⟨_,m⟩ := il X z n
      obtain ⟨_,k⟩ := ir z Y (Nat.succ.inj d)
      exact ⟨_,e ▸ Layout.fork m k⟩

def respects (E : List (α × α)) (c : α → Hue) : Prop := ∀ e ∈ E, c e.1 ≠ c e.2

lemma split_strip (m : s.length = deg l) :
    Strip (fork l r) x (s ++ z :: t) y ↔
      Strip l x s z ∧ Strip r z t y ∧ x ≠ y := by
  constructor
  · intro h
    generalize k : s ++ z :: t = w at h
    cases h with
    | split a b d =>
      obtain ⟨u,v⟩ := List.append_inj k (m.trans (strip_len a).symm)
      obtain ⟨e,g⟩ := List.cons.inj v
      exact ⟨by rw [u,e]; exact a,by rw [e,g]; exact b,d⟩
  rintro ⟨i,j,k⟩
  exact .split i j k

lemma respects_join {c : α → Hue} :
    respects (E ++ F) c ↔ respects E c ∧ respects F c := by
  simp only [respects,List.mem_append,or_imp,forall_and]

theorem check_layout (k : Layout T X S Y E) (c : α → Hue) :
    Strip T (c X) (S.map c) (c Y) ↔ respects E c := by
  induction k with
  | edge x y =>
    simp only [List.map_nil,respects,List.mem_singleton,forall_eq]
    exact ⟨strip_ne,.base⟩
  | @fork l r x z y s t e f a b il ir =>
    rw [List.map_append,List.map_cons,split_strip ((List.length_map c).trans (positions a)),il,ir]
    simp only [List.cons_append,respects,List.mem_cons,List.mem_append,or_imp,forall_and,
      forall_eq]
    tauto

end Canopy

end Xinghan.Plane
