import TreeOuterWheel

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


lemma skip_all (u : ∀ i, ¬ aa i) (h : Circulates aa bb) (c : FiveCaps aa bb) :
    ∀ i, bb i := by
  have e (i : Fin 5) : bb i ↔ bb (nxt (nxt i)) := by
    simpa only [u,false_or] using h i
  intro i
  have z : bb (nxt i) ↔ bb i := by
    have a := (e (nxt i)).trans (e (nxt (nxt (nxt i))))
    simpa only [nxt_cycle] using a
  rcases (c i).resolve_left (u i) with b|b|b
  · exact b
  · exact z.mp b
  exact z.mp ((e (nxt i)).mpr b)

def OnlyCircle (J : List Digit → Digit → Prop) :=
  (∀ i, adjacent5 J i) ∧ ∀ i, ¬ diagonal5 J i

def OnlyStar (J : List Digit → Digit → Prop) :=
  (∀ i, diagonal5 J i) ∧ ∀ i, ¬ adjacent5 J i

theorem circle_forces_star {W₁ : List Digit → Digit → ℤ}
    (h : PortLaw 4 K W₁) (g : AllCaps 4 K) (r : ∀ i, adjacent5 J i)
    (j : ¬ ∃ u y, J u y ∧ K u y) : OnlyCircle J ∧ OnlyStar K := by
  have u : ∀ i, ¬ adjacent5 K i := fun i v => j ⟨_,_,r i,v⟩
  have v := skip_all u (five_current h) (caps_from_trees h.symm g)
  exact ⟨⟨r,fun i t => j ⟨_,_,t,v i⟩⟩,v,u⟩

theorem only_obstruction {W₁ : List Digit → Digit → ℤ}
    (w : PortLaw 4 J W₀) (v : PortLaw 4 K W₁) (c : AllCaps 4 J) (d : AllCaps 4 K)
    (n : ¬ ∃ u y, J u y ∧ K u y) :
    (OnlyCircle J ∧ OnlyStar K) ∨ (OnlyCircle K ∧ OnlyStar J) := by
  have h := all_or_meet (five_current w) (five_current v)
    (caps_from_trees w.symm c) (caps_from_trees v.symm d)
  rcases h with ⟨i,t,g⟩|⟨i,t,g⟩|b|b
  · exact False.elim (n ⟨_,_,t,g⟩)
  · exact False.elim (n ⟨_,_,t,g⟩)
  · exact .inl (circle_forces_star v d b n)
  exact .inr (circle_forces_star w c b (fun ⟨u,y,i,k⟩ => n ⟨u,y,k,i⟩))

end Canopy

end Xinghan.Plane
