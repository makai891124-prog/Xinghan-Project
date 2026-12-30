import RimProbeFieldProduct

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


def rimAvoids (w : Fin 5 → Hue) (i : Hue) := ∀ j, w j ≠ i

def rimCycleOK (w : Fin 5 → Hue) : Prop := ∀ j, w j ≠ w (j+1)

lemma rimAvoids.unique {w : Fin 5 → Hue} (h : rimCycleOK w)
    (v : rimAvoids w i) (u : rimAvoids w j) : i = j := by
  by_contra k
  have s (n : Fin 5) : w n = w (n+2) := by
    have e (r a b c d : Hue) : a ≠ b → r ≠ a → r ≠ b → c ≠ a → c ≠ b →
        d ≠ a → d ≠ b → r ≠ c → c ≠ d → r = d := by
      intro l x y z t s h p q
      by_contra m
      have g : ({r,c,d,a,b} : Finset Hue).card = 5 := by
        simp [p,m,x,y,q,z,t,s,h,l]
      have j := Finset.card_le_univ ({r,c,d,a,b} : Finset Hue)
      rw [hueSize,g] at j
      omega
    exact e (w n) i j (w (n+1)) (w (n+2)) k (v _) (u _) (v _) (u _) (v _) (u _) (h n)
      (by simpa only [add_assoc,show (1:Fin 5)+1=2 by decide] using h (n+1))
  exact h 4 ((s 2).symm.trans (s 0).symm)

omit [IsDomain K] in
lemma fiveAvoid.as_product (y : Fin 5 → K) (x : K) :
    fiveAvoid y x = ∏ i, (x - y i) := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  simp [fiveAvoid,mul_assoc]

lemma fiveAvoid.nonzero (b : Hue ≃ K) (w : Fin 5 → Hue) (i : Hue) :
    fiveAvoid (b ∘ w) (b i) ≠ 0 ↔ rimAvoids w i := by
  rw [fiveAvoid.as_product,Finset.prod_ne_zero_iff]
  simp only [Function.comp_apply,sub_ne_zero,b.injective.ne_iff,
    Finset.mem_univ,forall_const,rimAvoids]
  exact forall_congr' (fun _ => ne_comm)
end Frontier

end Xinghan.Plane
