import RimProbeCutKernel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

variable {e : V × V} {p q w : V → Bool}

def hingeBits (a c d : V) (y : V → Bool) : Hue := (y a ^^ y c,y a ^^ y d)

omit [Fintype V] in
lemma hingeBits.step : ∀ i j k l u v : Bool, (i ^^ j) = (k ^^ l) →
    ((i ^^ (k ^^ u)) ^^ (j ^^ (l ^^ v))) = (u ^^ v) := by decide

omit [Fintype V] in
lemma hingeBits.slide {a c d : V} (s : hingeBits a c d w = hingeBits a c d p) (q : V → Bool) :
    hingeBits a c d (shadeMix w (shadeMix p q)) = hingeBits a c d q := by
  exact Prod.ext (hingeBits.step (w a) (w c) (p a) (p c) (q a) (q c) (congrArg Prod.fst s))
    (hingeBits.step (w a) (w d) (p a) (p d) (q a) (q d) (congrArg Prod.snd s))

omit [Fintype V] in
lemma shadeMix.swap_mid (x p q : V → Bool) :
    shadeMix (shadeMix x (shadeMix p q)) p = shadeMix x q := by
  funext i
  exact (by decide : ∀ a b c : Bool, ((a ^^ (b ^^ c)) ^^ b) = (a ^^ c)) _ _ _

lemma missedOnly.slide (h : p ∈ missedOnly E x e) (l : q ∈ missedOnly E x e)
    (r : w ∈ missedOnly E x e) : shadeMix w (shadeMix p q) ∈ missedOnly E x e := by
  have u : shadeMix w q ∈ fixedRows E x := by
    rw [fixedRows.diff,missedOnly.mem.mp r,missedOnly.mem.mp l]
  rw [missedOnly.mem,←missedOnly.mem.mp h,←fixedRows.diff,shadeMix.swap_mid]
  exact u
end Frontier

end Xinghan.Plane
