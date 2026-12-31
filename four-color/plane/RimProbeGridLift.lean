import RimProbeGridTall

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}

/-- A permutation of the four colours with every entry witnessed by
    the very same pair of records. It must match the marked cell. -/
structure gridMatch (z t : S → Hue) (x : S) (σ : Hue → Hue) : Prop where
  inj : Injective σ
  mark : σ (z x) = t x
  present : ∀ r, ∃ i, z i = r ∧ t i = σ r

theorem gridOrbit.lift (f : {c : Hue // c ≠ z x} → Hue) (h : Injective f)
    (g : ∀ i, f i ∈ gridOrbit z t x i) : ∃ σ, gridMatch z t x σ := by
  let F := fun r => if u : r = z x then t x else f ⟨r,u⟩
  have a : F (z x) = t x := by simp [F]
  have b {r} (k : r ≠ z x) : F r = f ⟨r,k⟩ := dite_eq_right k
  refine ⟨F,?_,a,?_⟩
  · intro r s q
    by_cases u : r = z x
    · subst r
      by_contra v
      rw [a,b (Ne.symm v)] at q
      exact (mem.mp (g _)).1 q.symm
    rw [b u] at q
    by_cases v : s = z x
    · rw [v,a] at q
      exact False.elim ((mem.mp (g _)).1 q)
    rw [b v] at q
    exact congrArg Subtype.val (h q)
  intro r
  by_cases u : r = z x
  · exact ⟨x,u.symm,by rw [u,a]⟩
  rw [b u]
  exact (mem.mp (g ⟨r,u⟩)).2

theorem gridMatch.exists_match (m : CriticalNet R S)
    (q : soloPaint R z x y) (k : soloPaint R t x y) :
    ∃ σ, gridMatch z t x σ := by
  obtain ⟨f,h,g⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (gridOrbit z t x)).mp (gridOrbit.tall m q k)
  exact gridOrbit.lift f h g

end Frontier

end Xinghan.Plane
