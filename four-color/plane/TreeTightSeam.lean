import TreeComplementary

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


lemma no_wheel (s : SymmetricPorts J) (w : OnlyStar J) : ¬WheelOpen J := by
  intro g
  obtain ⟨i,t⟩ := wheel_adjacent g s
  exact w.2 i t

/-- A failure, with every strictly smaller pair solvable, pins down
    the ten tested entries and also pins down which side is small. -/
theorem star_seam (h : Seam P A R U F m)
    (s : 0 < deg (fit P leaf)) (t : F.length ≤ deg A) (e : F.length = 4)
    (j : through (deg (fit P A)-1)) (z : ¬shared (fit P A) U) :
    (OnlyCircle (InsideOpen A F) ∧ OnlyStar (OutsideOpen P R) ∧ deg A = 4) ∨
    (OnlyCircle (OutsideOpen P R) ∧ OnlyStar (InsideOpen A F) ∧ deg (fit P leaf) = 1) := by
  have i := inner_law h.wide
  have o := outer_law h
  rw [e] at i o
  have c (H) (d : deg H + 1 = 4) := smaller_caps h s t j (e.trans d.symm)
  have r := only_obstruction i o (fun H d => (c H d).1) (fun H d => (c H d).2)
    (fun k => z ((seam_iff h).mpr k))
  rcases r with ⟨u,v⟩|⟨u,v⟩
  · have k : ¬5 ≤ deg A := fun p => no_wheel o.symm v (wheel_outer h e p j)
    exact .inl ⟨u,v,by omega⟩
  have k : ¬2 ≤ deg (fit P leaf) := fun p => no_wheel i.symm v (wheel_inner h e p j)
  exact .inr ⟨u,v,by omega⟩

def RigidSide (T U : Shape) : Prop :=
  ∀ P A R F m, fit P A = T → Seam P A R U F m →
    0 < deg (fit P leaf) → F.length ≤ deg A →
    4 ≤ F.length ∧ (F.length = 4 →
      (OnlyCircle (InsideOpen A F) ∧ OnlyStar (OutsideOpen P R) ∧ deg A = 4) ∨
      (OnlyCircle (OutsideOpen P R) ∧ OnlyStar (InsideOpen A F) ∧ deg (fit P leaf) = 1))

theorem stiff (j : through (deg T - 1)) (z : ¬shared T U) : RigidSide T U := by
  intro P A R F m e h s t
  subst T
  refine ⟨?_,fun d => star_seam h s t d j z⟩
  by_contra r
  exact z (remove_short h s t (by omega) j)

end Canopy

end Xinghan.Plane
