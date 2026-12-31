import RimProbeCutBound

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def shadeFactor (r : TwoBits) (a b : Bool) := if a = b then r else 1

lemma shadeFactor.bit : ∀ a b c d : Bool, (a,c) ≠ (b,d) →
    TwoBits.naming (a,c) - TwoBits.naming (b,d) =
    shadeFactor ⟨false,true⟩ a b * shadeFactor ⟨true,false⟩ c d *
      shadeFactor ⟨true,true⟩ (a ^^ c) (b ^^ d) := by
  decide

lemma shadeFactor.prod (r : TwoBits) (x : V → Bool) (E : Finset (V × V)) :
    (∏ e ∈ E, shadeFactor r (x e.1) (x e.2)) = r ^ shadeGap E x := by
  simp only [shadeFactor,←Finset.prod_filter,Finset.prod_const,shadeGap]

theorem cutBound.one (h : cutBound E t) (u : E.card = 3*t)
    (k : edgeLegal E (shadeHue x y)) :
    edgeReading E TwoBits.naming (shadeHue x y) = 1 := by
  have w (e) (a : e ∈ E) := shadeFactor.bit (x e.1) (x e.2) (y e.1) (y e.2) (k e a)
  unfold edgeReading shadeHue
  rw [Finset.prod_congr rfl w,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    shadeFactor.prod _ x,shadeFactor.prod _ y,shadeFactor.prod _ (fun a => x a ^^ y a)]
  change _ * (⟨true,true⟩:TwoBits)^shadeGap E (shadeMix x y) = _
  obtain ⟨l,p,r⟩ := h.flat u k
  rw [l,p,r,←mul_pow,←mul_pow]
  have a : (⟨false,true⟩:TwoBits)*⟨true,false⟩*⟨true,true⟩ = 1 := by decide
  rw [a,one_pow]
end Frontier

end Xinghan.Plane
