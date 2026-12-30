import RimProbeStarTurnB

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

def spareFlip (a b c : Hue) : Hue :=
  if c = a ∨ c = b then c else (xor (xor a.1 b.1) c.1,xor (xor a.2 b.2) c.2)

def edgeFlip (w : Fin 5 → Hue) (i : Fin 5) := spareFlip (w i) (w (i+1))

lemma spareFlip_moves : ∀ a b c : Hue, a ≠ b → c ≠ a → c ≠ b → spareFlip a b c ≠ c := by
  decide

lemma spareFlip_inverse : ∀ a b c : Hue, spareFlip a b (spareFlip a b c) = c := by
  decide

lemma spareFlip_free : ∀ a b c d : Hue, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    c ≠ d → spareFlip a b c = d := by
  decide

theorem SealedDisk.five_exchange (z : SealedDisk E p T) :
    Across E p T lockB lockB (edgeFlip lockB) := by
  have h := ((((z.turn0.trans z.turn1).trans z.turn2).trans z.turn3).trans z.turn4).trans
    (z.paint swapLast)
  have q : swapLast ∘ (five_vals q1 q0 q3 q0 q2) = lockB := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have r : (fun i => swapLast ∘ (rotateLeg4 i ∘ (rotateLeg3 i ∘
      (rotateLeg2 i ∘ (rotateLeg1 i ∘ rotateLeg0 i))))) = edgeFlip lockB := by
    funext i x
    exact (by decide : ∀ j y, swapLast (rotateLeg4 j (rotateLeg3 j
      (rotateLeg2 j (rotateLeg1 j (rotateLeg0 j y))))) = edgeFlip lockB j y) i x
  rw [q,r] at h
  exact h

end Frontier

end Xinghan.Plane
