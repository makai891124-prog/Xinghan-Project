import RimProbeSubgraph

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

def without (R : V → V → Prop) (a : V) (i j : V) := R i j ∧ i ≠ a ∧ j ≠ a

lemma Thin.without_site (k : Thin R a b c) (v : V) : Thin (without R v) a b c := by
  obtain ⟨d,h⟩ := k
  exact ⟨d,fun w m => h w (m.imp (fun e => e.1) (fun e => e.1))⟩

lemma Thin.spare_colour (k : Thin R a b c) (f : V → Hue) : ∃ x, allows R a f x := by
  obtain ⟨d,h⟩ := k
  obtain ⟨x,p,q,r⟩ := spare_of_three (f b) (f c) (f d)
  refine ⟨x,?_⟩
  intro v m
  rcases h v m with rfl|rfl|rfl
  · exact p.symm
  · exact q.symm
  · exact r.symm

variable [Fintype V]

lemma Thin.add_site (t : Thin R a b c) (r : ¬ R a a)
    (p : Kempe.Proper (without R a) f) :
    ∃ g, connect (inkStep (without R a)) f g ∧ Kempe.Proper R g := by
  obtain ⟨x,m⟩ := t.spare_colour f
  let g : V → Hue := fun i => if i = a then x else f i
  have far (i : V) (e : i ≠ a) : g i = f i := ite_eq_right e
  have atA : g a = x := ite_eq_left rfl
  have h : Kempe.Proper R g := by
    intro i j e
    by_cases l : i = a
    · subst i
      have k : j ≠ a := fun q => r (q ▸ e)
      rw [atA,far j k]
      exact m _ (.inl e)
    by_cases k : j = a
    · subst j
      rw [atA,far i l]
      exact (m _ (.inr e)).symm
    rw [far i l,far j k]
    exact p ⟨e,l,k⟩
  exact ⟨g,site_step p (fun _ _ e => h e.1) (fun i e => (far i e).symm),h⟩

def exterior (R : V → V → Prop) (u : Fin 6 → V) := without (without R (u 5)) (u 2)

/-- Starts with an arbitrary exterior colouring. The two erased vertices
    are isolated placeholders in the exterior relation. -/
theorem exterior_return (z : Hex R u) (d : Injective u)
    (s : Thin R (u 2) (u 1) (u 3)) (t : Thin R (u 5) (u 0) (u 4))
    (r : ¬ R (u 2) (u 2)) (w : ¬ R (u 5) (u 5))
    (p : Kempe.Proper (exterior R u) f) :
    ∃ g, connect (inkStep (exterior R u)) f g ∧
      ∃ x y, Kempe.Proper (putTwo R u) (writeBoth g x y) := by
  obtain ⟨f₁,e₁,p₁⟩ := (s.without_site (u 5)).add_site (fun h => r h.1) p
  obtain ⟨f₂,e₂,p₂⟩ := t.add_site w p₁
  obtain ⟨g,k,v⟩ := diamond_return z d s t p₂
  exact ⟨g,connect_trans e₁ (connect_trans (ink_mono (fun _ _ h => h.1) e₂)
    (ink_mono (fun _ _ h => h.1.1) k)),v⟩

end Frontier

end Xinghan.Plane
