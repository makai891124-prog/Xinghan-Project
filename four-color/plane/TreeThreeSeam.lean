import TreeThreeForms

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

variable {h h' : List Digit → ℤ}

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}


lemma meet_forms (j : AtLeastTwo J) (k : AtLeastTwo K) :
    ∃ x a, J x a ∧ K x a := by
  by_cases t : J [0,1,0] 1
  · by_cases g : K [0,1,0] 1
    · exact ⟨_,_,t,g⟩
    rcases j.2.2 with i|i
    · exact ⟨_,_,i,k.1.resolve_left g⟩
    exact ⟨_,_,i,k.2.1.resolve_left g⟩
  rcases k.2.2 with i|i
  · exact ⟨_,_,j.1.resolve_left t,i⟩
  exact ⟨_,_,j.2.1.resolve_left t,i⟩

theorem three_seam (h : Seam P A R U F m) (e : F.length = 3)
    (l : Opens (InsideOpen A F) tripleL ∧ Opens (OutsideOpen P R) tripleL)
    (r : Opens (InsideOpen A F) tripleR ∧ Opens (OutsideOpen P R) tripleR) :
    shared (fit P A) U := by
  have i := inner_law h.wide
  have o := outer_law h
  rw [e] at i o
  exact (seam_iff h).mpr (meet_forms (two_forms i l.1 r.1) (two_forms o l.2 r.2))

theorem remove_three (h : Seam P A R U F m)
    (s : 0 < deg (fit P leaf)) (t : F.length ≤ deg A) (e : F.length = 3)
    (j : through (deg (fit P A) - 1)) : shared (fit P A) U :=
  three_seam h e (smaller_caps h s t j (H:=tripleL) e) (smaller_caps h s t j (H:=tripleR) e)

theorem remove_one (h : Seam P A R U F m)
    (s : 0 < deg (fit P leaf)) (t : F.length ≤ deg A) (e : F.length = 1)
    (j : through (deg (fit P A) - 1)) : shared (fit P A) U := by
  obtain ⟨⟨u,a,l,i⟩,v,b,r,o⟩ := smaller_caps h s t j (H:=leaf) e
  cases l
  cases r
  have k := inside_sym _ _ (plus_rename (b-a)) i
  rw [List.map_singleton,show a+(b-a) = b by abel] at k
  exact seam_join h k o

theorem remove_short (h : Seam P A R U F m)
    (s : 0 < deg (fit P leaf)) (t : F.length ≤ deg A) (e : F.length ≤ 3)
    (j : through (deg (fit P A) - 1)) : shared (fit P A) U := by
  have g : 0 < F.length := by
    have v := h.wide
    cases F with
    | nil => rw [width] at v; omega
    | cons => simp
  rcases (show F.length = 1 ∨ F.length = 2 ∨ F.length = 3 by omega) with r|r|r
  · exact remove_one h s t r j
  · exact remove_two h s t r j
  exact remove_three h s t r j

end Canopy

end Xinghan.Plane
