import TreeRename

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


def stem := fork leaf leaf

lemma stem_run : Run stem u a ↔ ∃ b c : Digit, b ≠ c ∧ u = [b,c] ∧ a = -b-c := by
  constructor
  · intro h
    cases h with
    | join g k n =>
      cases g
      cases k
      exact ⟨_,_,n,rfl,rfl⟩
  rintro ⟨b,c,n,rfl,rfl⟩
  exact Run.join (.tip b) (.tip c) n

lemma root_vec (h : Run T x a) : (product x).2 = axis a := by
  obtain ⟨e,t,rfl⟩ := run_iff.mp h
  rw [product_labels T e t]

lemma forest_vec (h : ForestRun F u x) : (product u).2 = (product x).2 := by
  induction h with
  | nil => rfl
  | head g _ ih =>
    rw [product,product_append,times,times]
    simp only [ih,root_vec g]

lemma inside_vec (s : InsideOpen A F u a) : (product u).2 = axis a := by
  obtain ⟨x,i,j⟩ := s
  exact (forest_vec j).trans (root_vec i)

lemma two_inside (d : F.length = 2) (s : InsideOpen A F u a) : Run stem u a := by
  have v := inside_vec s
  obtain ⟨x,_,j⟩ := s
  have l := (forest_size j).1.trans d
  cases u with
  | nil => simp at l
  | cons b q =>
    rw [List.length_cons,Nat.succ_inj] at l
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp l
    have h : ∀ a b c : Digit, (product [b,c]).2 = axis a → b ≠ c ∧ a = -b-c := by decide
    obtain ⟨g,m⟩ := h _ _ _ v
    exact stem_run.mpr ⟨b,c,g,rfl,m⟩

lemma stem_full {J : List Digit → Digit → Prop} (j : SymmetricPorts J)
    (g : Opens J stem) (h : Run stem u a) : J u a := by
  obtain ⟨v,b,r,k⟩ := g
  obtain ⟨c,d,n,rfl,rfl⟩ := stem_run.mp r
  obtain ⟨i,l,m,rfl,rfl⟩ := stem_run.mp h
  obtain ⟨σ,s,t,w⟩ := rename_two n m
  simpa only [List.map_cons,List.map_nil,s.gate,t,w] using j s k

end Canopy

end Xinghan.Plane
