import RimProbeExchange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}
variable {r s : Hue}

variable [Fintype V]

lemma Patch.two_moves (h : Patch (allEdges R) u T) (v : f ∈ T)
    (p : Kempe.Proper R f) (q : Kempe.Proper R g) (k : Apart R a b)
    (far : ∀ c, c ≠ a → c ≠ b → f c = g c) : g ∈ T := by
  have ff : intact R a b f := fun _ _ _ _ _ _ e => p e
  have r : allows R a f (g a) := by
    intro i e
    obtain ⟨m,n⟩ := k.clear e (.inl rfl)
    rw [far i m n]
    exact proper_diff q e
  have s : allows R b f (f b) := fun _ e => proper_diff p e
  have w := shade_proper k ff r s
  have t : shade a b (g a) (f b) f ∈ T := by
    apply h.one_move (a:=a) v p w
    intro c z
    by_cases j : c = b
    · subst c
      exact (shade_second k.diff).symm
    exact (shade_else z j).symm
  apply h.one_move (a:=b) t w q
  intro c z
  by_cases e : c = a
  · subst c
    exact shade_first
  rw [shade_else e z,far c e z]

def frozen (u : Fin 6 → V) (T : Tables V) :=
  (T.image (shade (u 2) (u 5) q2 q2)).filter (fun g => g ∘ u = window q2 q2)

lemma frozen_open (pr : ∀ f ∈ T, Kempe.Proper R f) (v : g ∈ frozen u T) :
    g ∈ rest R u := by
  obtain ⟨e,r⟩ := Finset.mem_filter.mp v
  obtain ⟨f,m,rfl⟩ := Finset.mem_image.mp e
  exact rest_mem.mpr ⟨unseat (pr _ m) _ _,r⟩

lemma Patch.complete (h : Patch (allEdges R) u T) (pr : ∀ f ∈ T, Kempe.Proper R f)
    (k : Apart R (u 2) (u 5)) (v : g ∈ frozen u T)
    (p : allows R (u 2) g x) (q : allows R (u 5) g y) :
    shade (u 2) (u 5) x y g ∈ T := by
  have w := shade_proper k (rest_mem.mp (frozen_open pr v)).1 p q
  obtain ⟨f,m,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp v).1
  apply h.two_moves m (pr _ m) w k
  intro c r s
  rw [shade_last,shade_else r s]

end Frontier

end Xinghan.Plane
