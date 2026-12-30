import TreeGraft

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


lemma single_run : ForestRun [T] u x ↔ ∃ a : Digit, u = [a] ∧ Run T x a := by
  constructor
  · intro h
    cases h with
    | head g f =>
      cases f
      rw [List.append_nil]
      exact ⟨_,rfl,g⟩
  rintro ⟨a,rfl,h⟩
  simpa only [List.append_nil] using ForestRun.head h .nil

theorem unmount (j : Graft R F U) (k : Run U x a) :
    ∃ u, Run R u a ∧ ForestRun F u x := by
  induction j generalizing x a with
  | tip => exact ⟨[a],.tip a,single_run.mpr ⟨a,rfl,k⟩⟩
  | pair _ _ il ir =>
    cases k with
    | join g h d =>
      obtain ⟨p,u,s⟩ := il g
      obtain ⟨q,v,t⟩ := ir h
      exact ⟨p ++ q,.join u v d,forest_cat s t⟩

theorem mount (j : Graft R F U) (k : Run R u a) (s : ForestRun F u x) :
    Run U x a := by
  induction j generalizing x a u with
  | tip =>
    cases k
    obtain ⟨d,h,w⟩ := single_run.mp s
    exact (List.singleton_inj.mp h).symm ▸ w
  | pair l r il ir =>
    cases k with
    | join g h d =>
      obtain ⟨p,q,y,z,e,rfl,i,t⟩ := forest_cut s
      have r := List.append_inj e ((card_run g).trans
        ((graft_size l).1.symm.trans (forest_size i).1.symm))
      obtain ⟨rfl,rfl⟩ := r
      exact .join (il g i) (ir h t) d

theorem graft_iff (j : Graft R F U) :
    Run U x a ↔ ∃ u, Run R u a ∧ ForestRun F u x :=
  ⟨unmount j,fun ⟨_,r,s⟩ => mount j r s⟩

lemma forest_tips : ForestRun (List.replicate n leaf) u x ↔ x = u ∧ u.length = n := by
  induction n generalizing u x with
  | zero =>
    constructor
    · intro k; cases k; exact ⟨rfl,rfl⟩
    rintro ⟨rfl,k⟩
    rw [List.eq_nil_of_length_eq_zero k]
    exact .nil
  | succ n ih =>
    rw [List.replicate_succ]
    constructor
    · intro h
      cases h with
      | head g f =>
        cases g
        obtain ⟨rfl,d⟩ := ih.mp f
        exact ⟨rfl,by rw [List.length_cons,d]⟩
    rintro ⟨rfl,h⟩
    cases x with
    | nil => simp at h
    | cons a x =>
      rw [List.length_cons,Nat.succ_inj] at h
      exact .head (.tip a) (ih.mpr ⟨rfl,h⟩)

end Canopy

end Xinghan.Plane
