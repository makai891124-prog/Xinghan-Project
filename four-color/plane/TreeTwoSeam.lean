import TreeStem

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


theorem two_seam (h : Seam P A R U F m) (j : Graft stem F B) :
    shared (fit P A) U ↔ shared A B ∧ shared (fit P stem) R := by
  rw [seam_iff h,inside_open j,outside_open]
  constructor
  · rintro ⟨u,a,i,g⟩
    have v : F.length = 2 := (graft_size j).1
    have t := two_inside v i
    exact ⟨⟨u,a,t,i⟩,⟨u,a,t,g⟩⟩
  rintro ⟨i,u,a,t,o⟩
  exact ⟨u,a,stem_full (inside_sym A F) i t,o⟩

lemma smaller_caps (h : Seam P A R U F m)
    (s : 0 < deg (fit P leaf)) (t : F.length ≤ deg A)
    (j : through (deg (fit P A) - 1)) (d : F.length = deg H + 1) :
    Opens (InsideOpen A F) H ∧ Opens (OutsideOpen P R) H := by
  obtain ⟨B,g⟩ := graft_exists d
  have i := (graft_size g).2
  have k := (seam_degree h).1
  have a := h.wide
  rw [fit_deg P A] at j
  rw [←inside_open g,←outside_open]
  exact ⟨j A B (by omega) (by omega),
    j (fit P H) R (by rw [fit_deg P H]; omega) (by rw [fit_deg P H]; omega)⟩

theorem remove_two (h : Seam P A R U F m)
    (s : 0 < deg (fit P leaf)) (t : F.length ≤ deg A) (e : F.length = 2)
    (j : through (deg (fit P A) - 1)) : shared (fit P A) U := by
  have d : F.length = deg stem + 1 := e
  obtain ⟨B,g⟩ := graft_exists d
  rw [two_seam h g,inside_open g,outside_open]
  exact smaller_caps h s t j d

end Canopy

end Xinghan.Plane
