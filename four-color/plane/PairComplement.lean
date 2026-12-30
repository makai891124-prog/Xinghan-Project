import PairSignal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

open Fin.CommRing

lemma four_pull (r : f a ≠ f c) (s : f a ≠ f d) (t : f c ≠ f d)
    (u : f a ≠ f e) (v : f a ≠ f l)
    (p : fourSites c d e l (readFirst f) = 0)
    (q : fourSites c d e l (secondColumn f) = 0) :
    sameUnordered f c d e l := by
  have add (x y z m n : Fin 2) (h : x+y+z+m = 0) (w : x+y+z+n = 0) : m = n :=
    add_left_cancel (h.trans w.symm)
  have two (j k : V) (m : readFirst f j = readFirst f k)
      (n : secondColumn f j = secondColumn f k) : f j = f k := by
    have t : Injective bitValue := by
      intro a b
      cases a <;> cases b <;> decide
    exact Prod.ext (t m) (t n)
  unfold fourSites at p q
  by_cases c₀ : f c = f e
  · have id₀ : ∀ x y z : Fin 2, x+y+x+z = 0 → y = z := by decide
    simp only [readFirst,secondColumn] at p q
    rw [c₀] at p q
    exact .inl ⟨c₀,two _ _ (id₀ _ _ _ p) (id₀ _ _ _ q)⟩
  by_cases d₀ : f d = f e
  · have id₀ : ∀ x y z : Fin 2, x+y+y+z = 0 → x = z := by decide
    simp only [readFirst,secondColumn] at p q
    rw [d₀] at p q
    exact .inr ⟨two _ _ (id₀ _ _ _ p) (id₀ _ _ _ q),d₀⟩
  have w := coloured_four (fun k => bitValue k.1) even_first t c₀ r.symm d₀ s.symm u.symm
  have j := coloured_four (fun k => bitValue k.2) (by decide) t c₀ r.symm d₀ s.symm u.symm
  exact False.elim (v (two _ _ (add _ _ _ _ _ w p) (add _ _ _ _ _ j q)))

lemma collision_failure (r : Neighbours R) (k : TwinSides R x i a b c d e h l)
    (p : exteriorRow R x i a b e h f) (m : sameUnordered f c d e l) :
    f a ≠ f e ∧ f a ≠ f l := by
  obtain ⟨u,v,_⟩ := exterior_triangle r k p
  rcases m with ⟨a,b⟩|⟨a,b⟩ <;> rw [←a,←b] <;> exact ⟨by assumption,by assumption⟩

lemma bit_cancel : ∀ i j k : Fin 2, i+j+k+k = 0 → i+j = 0 := by decide

end Xinghan.Plane
