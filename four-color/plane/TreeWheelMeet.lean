import TreeFiveCycle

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


lemma spread_neighbors (v : Spread bb) : ∃ i, bb i ∧ bb (nxt i) := by
  have b : ∃ i, bb i := by
    rcases v 0 with h|h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
    exact ⟨_,h⟩
  obtain ⟨i,x⟩ := b
  by_cases y : bb (nxt i)
  · exact ⟨i,x,y⟩
  by_cases u : bb (nxt (nxt (nxt (nxt i))))
  · exact ⟨_,u,by rw [nxt_cycle]; exact x⟩
  have r := ((v (nxt i)).resolve_left y).resolve_right u
  have w := v (nxt (nxt (nxt i)))
  simp only [nxt_cycle] at w
  exact ⟨_,r,w.resolve_right (not_or.mpr ⟨u,y⟩)⟩

lemma two_neighbor_conflict (h : Circulates aa bb) (g : Circulates cc dd)
    (s : Spread bb) (t : Spread dd)
    (k : ∀ i, aa i → ¬cc i) (l : ∀ i, bb i → ¬dd i) : False := by
  obtain ⟨i,b,c⟩ := spread_neighbors s
  have x := l i b
  have y := l (nxt i) c
  have u := ((t i).resolve_left x).resolve_left y
  have n : ¬bb (nxt (nxt (nxt i))) := fun v => l _ v u
  have a₁ := ((h (nxt i)).mp (.inr c)).resolve_right n
  have p := h (nxt (nxt (nxt i)))
  have q := g (nxt (nxt (nxt (nxt i))))
  simp only [nxt_cycle] at p q
  have a₄ := (p.mpr (.inr b)).resolve_right n
  rcases (t (nxt i)).resolve_left y with r|r
  · exact k _ a₁ (((g i).mpr (.inr r)).resolve_right x)
  exact k _ a₄ ((q.mp (.inr r)).resolve_right y)

theorem all_or_meet (h : Circulates aa bb) (g : Circulates cc dd)
    (s : FiveCaps aa bb) (t : FiveCaps cc dd) :
    (∃ i, aa i ∧ cc i) ∨ (∃ i, bb i ∧ dd i) ∨ (∀ i, aa i) ∨ (∀ i, cc i) := by
  by_cases p : ∀ i, aa i
  · exact .inr (.inr (.inl p))
  by_cases q : ∀ i, cc i
  · exact .inr (.inr (.inr q))
  by_contra r
  exact two_neighbor_conflict h g (cycle_or_spread h s p) (cycle_or_spread g t q)
    (fun i u v => r (.inl ⟨i,u,v⟩)) (fun i u v => r (.inr (.inl ⟨i,u,v⟩)))

theorem wheel_meet (h : Circulates aa bb) (g : Circulates cc dd)
    (s : FiveCaps aa bb) (t : FiveCaps cc dd)
    (u : ∃ i, aa i) (v : ∃ i, cc i) : (∃ i, aa i ∧ cc i) ∨ (∃ i, bb i ∧ dd i) := by
  obtain ⟨i,m⟩ := u
  obtain ⟨j,n⟩ := v
  rcases all_or_meet h g s t with k|k|k|k
  · exact .inl k
  · exact .inr k
  · exact .inl ⟨j,k j,n⟩
  exact .inl ⟨i,m,k i⟩

end Canopy

end Xinghan.Plane
