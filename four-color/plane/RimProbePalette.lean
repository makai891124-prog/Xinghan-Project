import RimProbeSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


def q0 : Hue := (false,false)
def q1 : Hue := (false,true)
def q2 : Hue := (true,false)
def q3 : Hue := (true,true)

def palette (a b c d : Hue) (i : Hue) : Hue :=
  match i with
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

def perm6 (a b c d : Hue) (r : Hue → Hue)
    (h : r a = q0 ∧ r b = q1 ∧ r c = q2 ∧ r d = q3) : Hue ≃ Hue :=
  Equiv.ofBijective (palette a b c d) (Finite.injective_iff_bijective.mp
    (show LeftInverse r (palette a b c d) from by
      rintro ⟨_|_,_|_⟩
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2).injective)

lemma Patch.relabel (h : Patch E u T) {t s : Six} (σ : Hue ≃ Hue) (e : σ ∘ t = s) :
    weightAt u T t = weightAt u T s := (h.rename_eq σ t).trans (congrArg _ e)

lemma hue_ext {a b : Hue} (x : a.1 = b.1) (y : a.2 = b.2) : a = b := Prod.ext x y

lemma opposite_bit {a b : Hue} (d : a ≠ b) (e : a.1 = b.1) : b.2 = !a.2 := by
  have v : a.2 ≠ b.2 := fun t => d (hue_ext e t)
  cases x : a.2 <;> cases y : b.2 <;> simp_all

lemma opposite_again {a b : Hue} {v : Bool} (d : a ≠ b) (e : a.1 = b.1)
    (g : a.2 = v) : b.2 = !v := (opposite_bit d e).trans (congrArg (!·) g)

lemma clean_grid {A : (Bool × Bool) → Six} {i j k l : Fin 6} {p : Fin 6 → Bool}
    (h : Patch E u T) (d : i < j) (e : j < k) (g : k < l) (a : alt p i j k l)
    (inj : Injective A) (pin : ∀ x, pins p i j (A x))
    (total : ∀ t, nearSix t → pins p i j t → ∃ x, A x = t)
    (b : ∀ x, (A x k).2 = x.1 ∧ (A x l).2 = x.2) :
    weightAt u T (A (true,true)) - weightAt u T (A (true,false))
       - weightAt u T (A (false,true)) + weightAt u T (A (false,false)) = 0 := by
  have z := grid_zero h.disk h.flex d e g a A inj pin (fun f r => total _ (h.around f r))
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,product4,parity,
      (fun x => (pin x).2.1),(fun x => (pin x).2.2),
      (fun x => (b x).1),(fun x => (b x).2),
      Bool.false_eq_true,ite_false,ite_true] at z
  omega

end Frontier

end Xinghan.Plane
