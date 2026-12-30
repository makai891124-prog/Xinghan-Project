import TreeFlux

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

def ordered (X : ℕ) (S : List ℕ) (Y : ℕ) :=
  X < Y ∧ (∀ a ∈ S, X < a ∧ a < Y) ∧ S.Pairwise (· < ·)

lemma ordered_split (h : ordered X (S ++ Z :: W) Y) :
    ordered X S Z ∧ ordered Z W Y := by
  obtain ⟨_,d,p⟩ := h
  obtain ⟨k,l⟩ := d Z (by simp)
  obtain ⟨s,w,t⟩ := List.pairwise_append.mp p
  obtain ⟨c,b⟩ := List.pairwise_cons.mp w
  exact ⟨⟨k,fun i a => ⟨(d i (List.mem_append.mpr (.inl a))).1,t i a Z (by simp)⟩,s⟩,
    l,fun j a => ⟨c j a,(d j (List.mem_append.mpr (.inr (List.mem_cons_of_mem Z a)))).2⟩,b⟩

def bound (X Y : ℕ) (e : ℕ × ℕ) := X ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ Y

def nested (e f : ℕ × ℕ) :=
  e.2 ≤ f.1 ∨ f.2 ≤ e.1 ∨ (e.1 ≤ f.1 ∧ f.2 ≤ e.2) ∨ (f.1 ≤ e.1 ∧ e.2 ≤ f.2)

theorem all_inside (k : Layout T X S Y E) (o : ordered X S Y) :
    ∀ e ∈ E, bound X Y e := by
  induction k with
  | edge x y =>
    intro e h
    rw [List.mem_singleton] at h
    subst e
    exact ⟨le_rfl,o.1,le_rfl⟩
  | @fork l r x z y s t e f a b il ir =>
    obtain ⟨p,q⟩ := ordered_split o
    intro g h
    rw [List.cons_append,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · exact ⟨le_rfl,o.1,le_rfl⟩
    · obtain ⟨u,v,w⟩ := il p g h
      exact ⟨u,v,le_trans w q.1.le⟩
    · obtain ⟨u,v,w⟩ := ir q g h
      exact ⟨le_trans p.1.le u,v,w⟩

theorem no_cross (k : Layout T X S Y E) (o : ordered X S Y) :
    ∀ e ∈ E, ∀ f ∈ E, nested e f := by
  induction k with
  | edge x y =>
    intro e h f g
    rw [List.mem_singleton] at h g
    subst e f
    exact .inr (.inr (.inl ⟨le_rfl,le_rfl⟩))
  | @fork l r x z y s t e f a b il ir =>
    obtain ⟨p,q⟩ := ordered_split o
    intro u h v g
    have d := all_inside (Layout.fork a b) o
    have j := d u h
    have m := d v g
    rw [List.cons_append,List.mem_cons,List.mem_append] at h g
    rcases h with rfl|h
    · exact .inr (.inr (.inl ⟨m.1,m.2.2⟩))
    rcases g with rfl|g
    · exact .inr (.inr (.inr ⟨j.1,j.2.2⟩))
    rcases h with h|h <;> rcases g with g|g
    · exact il p u h v g
    · exact .inl (le_trans (all_inside a p _ h).2.2 (all_inside b q _ g).1)
    · exact .inr (.inl (le_trans (all_inside a p _ g).2.2 (all_inside b q _ h).1))
    · exact ir q u h v g

def places (n : ℕ) := List.ofFn (fun i : Fin n => i.val + 2)

lemma places_sorted (n : ℕ) :
    ordered 0 (places n) (n+2) ∧ ordered 1 (places n) (n+3) := by
  have t : (places n).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (fun _ _ k => Nat.add_lt_add_right k _)
  refine ⟨⟨by omega,?_,t⟩,by omega,?_,t⟩ <;>
    intro i h <;> obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h <;> omega

end Canopy

end Xinghan.Plane
