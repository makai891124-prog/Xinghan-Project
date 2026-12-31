import RimProbeGridAll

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
variable {F : Finset S} {j₀ : S × S}

variable {P : S → Prop}

/-- Around a fixed vertex, consistency propagates between consecutive
    neighbours, including fans of unbounded length. -/
lemma fillsTriangles.star (m : fanFrame R S) (g : fillsTriangles R P)
    (a : P i) (b : P j) (h : R i j) (u : R i w) : P w := by
  obtain ⟨p,f⟩ := m.star i
  let r : Fin (friends R S i.val).card → S :=
    fun y => ⟨p y,(m.names _ _ (f.spoke y)).2⟩
  have l (v k : Fin (friends R S i.val).card) (e : v.val+1=k.val) :
      P (r v) ↔ P (r k) :=
    ⟨g i (r v) (r k) (f.spoke v) (f.step e) (f.spoke k) a,
      g i (r k) (r v) (f.spoke k) (m.simple.back _ _ (f.step e)) (f.spoke v) a⟩
  have line (v k : Fin (friends R S i.val).card) (t : v ≤ k) :
      P (r v) ↔ P (r k) := by
    induction e : k.val generalizing k with
    | zero => rw [show v = k by omega]
    | succ n ih =>
      by_cases d : v = k
      · rw [d]
      let y : Fin (friends R S i.val).card := ⟨n,by omega⟩
      have h : y.val = n := rfl
      exact (ih y (show v ≤ y by omega) h).trans (l y k (by omega))
  obtain ⟨v,d⟩ := f.full _ h
  obtain ⟨k,e⟩ := f.full _ u
  have t : r v = j := Subtype.ext d
  have s : r k = w := Subtype.ext e
  rw [←t] at b
  rw [←s]
  rcases le_total v k with o|o
  · exact (line v k o).mp b
  exact (line k v o).mpr b

end Frontier

end Xinghan.Plane
