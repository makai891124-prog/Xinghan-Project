import RimProbeIsolate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


def weave (p s : Fin 6 → Bool) : Six := fun i => (p i,s i)

lemma weave_eq {t : Six} {p s : Fin 6 → Bool} (a : firstMap t = p)
    (b : (fun i => (t i).2) = s) : weave p s = t := by
  funext i
  exact hue_ext (congrFun a i).symm (congrFun b i).symm

lemma forced {t : Six} {p : Fin 6 → Bool} (a : firstMap t = p)
    {i j : Fin 6} {b : Bool} (d : t i ≠ t j) (r : p i = p j) (s : (t i).2 = b) :
    (t j).2 = !b :=
  opposite_again d ((congrFun a i).trans (r.trans (congrFun a j).symm)) s

lemma read_grid {A : (Bool × Bool) → Six} {k l : Fin 6}
    (b : ∀ x, (A x k).2 = x.1 ∧ (A x l).2 = x.2) : Injective A := by
  intro x y e
  obtain ⟨r,s⟩ := b x
  rw [e] at r s
  exact Prod.ext (r.symm.trans (b y).1) (s.symm.trans (b y).2)

lemma width_grid {A : ((Bool × Bool) × (Bool × Bool)) → Six}
    {i j k l : Fin 6} {p : Fin 6 → Bool}
    (h : Patch E u T) (d : i < j) (e : j < k) (g : k < l) (a : alt p i j k l)
    (inj : Injective A) (pin : ∀ x, pins p i j (A x))
    (total : ∀ t, nearSix t → pins p i j t → ∃ x, A x = t)
    (b : ∀ x, (A x k).2 = x.1.1 ∧ (A x l).2 = x.1.2) :
    (∑ x, (∑ y, ((if x.1 = x.2 then (1 : ℤ) else -1) * weightAt u T (A (x,y))))) = 0 := by
  have z := grid_zero h.disk h.flex d e g a A inj pin (fun f r => total _ (h.around f r))
  rw [Fintype.sum_prod_type] at z
  rw [← z]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [product4,parity,(pin (x,y)).2.1,(pin (x,y)).2.2,
    (b (x,y)).1,(b (x,y)).2]
  rcases x with ⟨_|_,_|_⟩ <;> rfl

end Frontier

end Xinghan.Plane
