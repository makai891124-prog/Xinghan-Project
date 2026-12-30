import RimProbeBridgeArc

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

lemma swap_walks {i j k l : V} (h : Kempe.Noncrossing R i j k l) :
    Kempe.Noncrossing R j i l k := by
  rintro ⟨P,Q,a,b,c⟩
  exact h ⟨Q,P,b,a,fun _ e d => c _ d e⟩

variable [Fintype V]

lemma ApexRim.skip_left (z : CriticalNet R S) (h : ApexRim R x u)
    (off : y ≠ x) (far : ∀ i, u i ≠ y) (e : R (u a) y) (f : R (u c) y)
    (ac : a < c) : R (u a) (u c) := by
  by_contra no
  have t : a.val + 1 ≠ c.val := fun q => no (h.step q)
  let b : Fin n := ⟨a.val+1,by omega⟩
  have r : b.val = a.val+1 := rfl
  by_cases m : c.val+1 = n
  · have g : a.val ≠ 0 := fun q => no (z.simple.back _ _ (h.close m q))
    let d : Fin n := ⟨0,by omega⟩
    have l : d.val = 0 := rfl
    have v := swap_walks (h.uncross z (show d < a by omega) (show a < b by omega)
      (show b < c by omega))
    exact h.bypass z off far e f ac.ne (b:=d) (d:=b)
      (by omega) (by omega) (by omega) (by omega) v
  let d : Fin n := ⟨c.val+1,by omega⟩
  have w : d.val = c.val+1 := rfl
  exact h.bypass z off far e f ac.ne (b:=b) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (h.uncross z (by omega) (by omega) (by omega))

theorem ApexRim.shortcut (z : CriticalNet R S) (h : ApexRim R x u)
    (off : y ≠ x) (far : ∀ i, u i ≠ y) (e : R (u a) y) (f : R (u c) y)
    (ac : a ≠ c) : R (u a) (u c) := by
  rcases lt_or_gt_of_ne ac with l|l
  · exact h.skip_left z off far e f l
  exact z.simple.back _ _ (h.skip_left z off far f e l)

end Frontier

end Xinghan.Plane
