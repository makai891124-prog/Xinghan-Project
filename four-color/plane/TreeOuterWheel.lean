import TreeWheelInsert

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


lemma wheel_outer_run (h : Seam P closingFan R Z fourChain m)
    (s : shared (fit P closingFan) Z) : WheelOpen (OutsideOpen P R) := by
  obtain ⟨u,a,f,k⟩ := (seam_iff h).mp s
  obtain ⟨t,b,j,g,v⟩ := fan_interface f
  exact ⟨u,a,t,b,k,j,g,v⟩

theorem wheel_outer (h : Seam P A R U F m) (e : F.length = 4)
    (s : 5 ≤ deg A) (j : through (deg (fit P A)-1)) :
    WheelOpen (OutsideOpen P R) := by
  have i := (seam_degree h).1
  have z := h.room
  have t : fourChain.length = 4 := rfl
  have f : (seamList P fourChain m).length = deg R + 1 := by
    simp only [seamList,List.length_append,List.length_replicate,t]
    omega
  obtain ⟨Z,g⟩ := graft_exists f
  have k : Seam P closingFan R Z fourChain m := ⟨g,rfl,z⟩
  apply wheel_outer_run k
  rw [fit_deg P A] at j
  apply j _ _ _ (seam_degree k).2
  rw [fit_deg P closingFan,show deg closingFan = 4 by rfl]
  omega

theorem four_seam {W₁ : List Digit → Digit → ℤ}
    (w : PortLaw 4 J W₀) (v : PortLaw 4 K W₁) (c : AllCaps 4 J) (d : AllCaps 4 K)
    (a : WheelOpen J) (b : WheelOpen K) :
    ∃ u y, J u y ∧ K u y := by
  have h := wheel_meet (five_current w) (five_current v) (caps_from_trees w.symm c)
    (caps_from_trees v.symm d) (wheel_adjacent a w.symm) (wheel_adjacent b v.symm)
  rcases h with ⟨i,t,g⟩|⟨i,t,g⟩
  · exact ⟨_,_,t,g⟩
  exact ⟨_,_,t,g⟩

theorem remove_four (h : Seam P A R U F m)
    (s : 2 ≤ deg (fit P leaf)) (t : 5 ≤ deg A) (e : F.length = 4)
    (j : through (deg (fit P A)-1)) : shared (fit P A) U := by
  have i := inner_law h.wide
  have o := outer_law h
  rw [e] at i o
  have c (H) (d : deg H + 1 = 4) := smaller_caps h (by omega) (by omega) j (e.trans d.symm)
  exact (seam_iff h).mpr (four_seam i o (fun H d => (c H d).1) (fun H d => (c H d).2)
    (wheel_inner h e s j) (wheel_outer h e t j))

end Canopy

end Xinghan.Plane
