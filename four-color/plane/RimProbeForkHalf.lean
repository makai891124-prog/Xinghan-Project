import RimProbeForkJoin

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

variable {c d : V}

lemma missedOnly.mix (k : w ∈ missedOnly E x e) :
    shadeMix w x ∈ missedOnly E x e := by
  rw [missedOnly.mem,uncovered.symm]
  have f : shadeMix w x = shadeMix x w := funext fun i => Bool.xor_comm _ _
  rw [f,uncovered.mix,←missedOnly.mem]
  exact k

/-- If the two flanks agree in every completion, exactly half yield the
    two positive hinge bits. The involution adds the first field. -/
lemma hingeSlice.half (l : x e.1 ≠ x c)
    (h : ∀ w ∈ missedOnly E x e, w c = w d) :
    (missedOnly E x e).card = 2 * (hingeSlice E x e c d (true,true)).card := by
  let T := missedOnly E x e
  let G := T.filter fun y => y e.1 ≠ y c
  let F := T.filter fun y => ¬ y e.1 ≠ y c
  have g : hingeSlice E x e c d (true,true) = G := by
    ext y
    unfold G
    rw [hingeSlice,Finset.mem_filter,Finset.mem_filter]
    apply and_congr_right
    intro j
    rw [hingeBits,hingeBits.top,h _ j,and_self]
  have k : G.card = F.card := by
    refine Finset.card_bij (fun y _ => shadeMix y x) ?_ ?_ ?_
    · intro y s
      obtain ⟨a,b⟩ := Finset.mem_filter.mp s
      exact Finset.mem_filter.mpr ⟨missedOnly.mix a,not_not.mpr (cutMaxOn.bit _ _ _ _ b l)⟩
    · exact fun _ _ _ _ a => (shadeMix.cancel _ _ _).mp a
    intro y s
    obtain ⟨a,b⟩ := Finset.mem_filter.mp s
    refine ⟨shadeMix y x,Finset.mem_filter.mpr ⟨missedOnly.mix a,?_⟩,shadeMix.double _ _⟩
    exact (by decide : ∀ i j m n : Bool, (¬ i ≠ j) → m ≠ n → (i ^^ m) ≠ (j ^^ n)) _ _ _ _ b l
  have q : G.card + F.card = T.card := Finset.card_filter_add_card_filter_not (fun y : V → Bool => y e.1 ≠ y c)
  change T.card = _
  rw [g]
  omega

end Frontier

end Xinghan.Plane
