import TreeSubword

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

def paired (T U : Shape) := (digits T).zip (digits U)

lemma two_projections (g : deg T = deg U) :
    (paired T U).map Prod.fst = digits T ∧ (paired T U).map Prod.snd = digits U := by
  have l : (digits T).length = (digits U).length := by rw [digits,digits,print_length,print_length,g]
  exact ⟨List.map_fst_zip l.le,List.map_snd_zip l.ge⟩

lemma paired_len (g : deg T = deg U) : (paired T U).length = deg T + 1 := by
  rw [paired,List.length_zip,digits,digits,print_length,print_length,g,min_self]

lemma paired_unique (j : deg T = deg U) (k : deg L = deg M)
    (t : paired T U = paired L M) : T = L ∧ U = M := by
  have d := two_projections j
  rw [t,(two_projections k).1,(two_projections k).2] at d
  exact ⟨(print_prefix T L 0 (congrArg (· ++ []) d.1.symm)).1,
    (print_prefix U M 0 (congrArg (· ++ []) d.2.symm)).1⟩

theorem window (j : deg T = deg U) (g : deg A = deg B) (k : shared T U)
    (m : (paired T U).drop i = paired A B ++ e) : shared A B := by
  obtain ⟨x,p,q⟩ := k
  obtain ⟨a,u⟩ := parses_run.mp p
  obtain ⟨b,v⟩ := parses_run.mp q
  have l := congrArg (List.map Prod.fst) m
  have r := congrArg (List.map Prod.snd) m
  rw [List.map_drop,(two_projections j).1,List.map_append,(two_projections g).1] at l
  rw [List.map_drop,(two_projections j).2,List.map_append,(two_projections g).2] at r
  have t := extract_run u l
  rw [g] at t
  exact ⟨_,parses_run.mpr t,parses_run.mpr (extract_run v r)⟩

def viable (p : List (ℕ × ℕ)) :=
  ∃ T U, deg T = deg U ∧ shared T U ∧ paired T U = p

def avoids (p q : List (ℕ × ℕ)) := ∀ i e, p.drop i ≠ q ++ e

theorem excludes (k : viable p) (j : deg A = deg B) (a : ¬ shared A B) :
    avoids p (paired A B) := by
  obtain ⟨T,U,g,h,rfl⟩ := k
  exact fun _ _ w => a (window g j h w)

lemma drop_avoids (s : avoids p q) (m : ℕ) : avoids (p.drop m) q := by
  intro i e h
  rw [List.drop_drop] at h
  exact s _ _ h

lemma take_avoids (s : avoids p q) (m : ℕ) : p.take m ≠ q := by
  intro h
  have w := List.take_append_drop m p
  rw [h] at w
  exact s 0 _ w.symm

end Canopy

end Xinghan.Plane
