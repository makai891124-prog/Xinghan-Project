import TreeOneSpoke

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

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}


lemma wheel_inner_run (h : width F = deg A + 1) (g : Graft (fanR 4) (F ++ [leaf]) Z)
    (s : shared (fork A leaf) Z) : WheelOpen (InsideOpen A F) := by
  obtain ⟨x,p,q⟩ := s
  obtain ⟨a,t⟩ := parses_run.mp p
  obtain ⟨b,w⟩ := parses_run.mp q
  obtain rfl := run_unique t w
  cases t with
  | @join _ _ y z c d k l n =>
    cases l
    obtain ⟨v,r,f⟩ := unmount g w
    obtain ⟨u,j,i,m,rfl,e,t,o⟩ := forest_cut f
    obtain ⟨rfl,rfl⟩ := List.append_inj e ((card_run k).trans (h.symm.trans (forest_size t).2.symm))
    obtain ⟨s,rfl,b⟩ := single_run.mp o
    cases b
    exact ⟨u,c,_,_,⟨_,k,t⟩,r,n,rfl⟩

theorem wheel_inner (h : Seam P A R U F m) (e : F.length = 4)
    (s : 2 ≤ deg (fit P leaf)) (j : through (deg (fit P A)-1)) :
    WheelOpen (InsideOpen A F) := by
  have d : (F ++ [leaf]).length = deg (fanR 4) + 1 := by
    rw [List.length_append,e]; rfl
  obtain ⟨Z,g⟩ := graft_exists d
  apply wheel_inner_run h.wide g
  have t := (graft_size g).2
  rw [width_join,h.wide,width,width,deg] at t
  rw [fit_deg P A] at j
  apply j <;> simp only [deg] <;> omega

end Canopy

end Xinghan.Plane
