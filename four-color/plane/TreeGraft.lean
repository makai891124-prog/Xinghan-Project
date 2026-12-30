import TreeMemory

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}


/-- Replace all leaves, in order, by the indicated forest. -/
inductive Graft : Shape → List Shape → Shape → Prop where
  | tip (T : Shape) : Graft leaf [T] T
  | pair {l r L R : Shape} {F Gs : List Shape} : Graft l F L → Graft r Gs R →
      Graft (fork l r) (F ++ Gs) (fork L R)

/-- A sequence of root labels and the concatenation of the leaf readings. -/
inductive ForestRun : List Shape → List Digit → List Digit → Prop where
  | nil : ForestRun [] [] []
  | head {T : Shape} {F : List Shape} {a : Digit} {u x y : List Digit} : Run T x a → ForestRun F u y →
      ForestRun (T :: F) (a :: u) (x ++ y)

def width : List Shape → ℕ
  | [] => 0
  | T :: F => deg T + 1 + width F

lemma width_join (F Gs : List Shape) : width (F ++ Gs) = width F + width Gs := by
  induction F with
  | nil => simp [width]
  | cons a s ih => rw [List.cons_append,width,width,ih]; omega

lemma width_tips (k : ℕ) : width (List.replicate k leaf) = k := by
  induction k with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,width,ih,deg,add_comm]

lemma graft_size (j : Graft R F U) :
    F.length = deg R + 1 ∧ width F = deg U + 1 := by
  induction j with
  | tip => simp [width,deg]
  | pair _ _ a b =>
    rw [List.length_append,width_join,a.1,b.1,a.2,b.2,deg,deg]
    omega

lemma forest_size (j : ForestRun F u x) : u.length = F.length ∧ x.length = width F := by
  induction j with
  | nil => exact ⟨rfl,rfl⟩
  | head r _ b =>
    rw [List.length_cons,List.length_cons,List.length_append,width,b.1,b.2,card_run r]
    exact ⟨rfl,rfl⟩

lemma forest_cat (r : ForestRun F u x) (s : ForestRun Gs v y) :
    ForestRun (F ++ Gs) (u ++ v) (x ++ y) := by
  induction r with
  | nil => exact s
  | head a _ ih =>
    rw [List.cons_append,List.cons_append,List.append_assoc]
    exact .head a ih

lemma forest_cut (h : ForestRun (F ++ Gs) u x) :
    ∃ p q y z, u = p ++ q ∧ x = y ++ z ∧ ForestRun F p y ∧ ForestRun Gs q z := by
  induction F generalizing u x with
  | nil => exact ⟨[],u,[],x,rfl,rfl,.nil,h⟩
  | cons T F ih =>
    rw [List.cons_append] at h
    cases h with
    | @head _ _ a s t w g k =>
      obtain ⟨p,q,y,z,rfl,rfl,r,b⟩ := ih k
      exact ⟨a::p,q,t++y,z,rfl,(List.append_assoc _ _ _).symm,.head g r,b⟩

end Canopy

end Xinghan.Plane
