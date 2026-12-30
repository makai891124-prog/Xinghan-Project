import RimProbeLoadWatch

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable [Fintype V]

theorem FullFan.paired_watch (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (d : f ∘ p = w₁) (a : l ≠ r₀)
    (n : readsTwo R x p q f i) (b : readsTwo R x p q f (i+2))
    (m : ∀ j, watches w₁ l r₀ j ∨ watches w₁ l r₀ (j+2)) :
    noFloat R S x p f l r₀ :=
  (m i).elim (fun c => h.detect z k u d a c n) (fun c => h.detect z k u d a c b)

theorem FullFan.forbid_readers (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ holes R x) (r : g ∈ holes R x)
    (s : f ∘ p = lockB) (t : g ∘ p = stepWord) (v : ∀ y, keepsLast (f y) (g y))
    (a : readsTwo R x p q f i) (b : readsTwo R x p q f (i+2))
    (c : readsTwo R x p q g j) (d : readsTwo R x p q g (j+2)) : False := by
  apply h.six_obstruction z u r s t v
  · exact (h.paired_watch z k u s (by decide : q0 ≠ q1) a b (by unfold watches Two;decide)).meets
  · exact (h.paired_watch z k u s (by decide : q2 ≠ q3) a b (by unfold watches Two;decide)).meets
  · exact (h.paired_watch z k u s (by decide : q0 ≠ q2) a b (by unfold watches Two;decide)).meets
  · exact (h.paired_watch z k u s (by decide : q1 ≠ q2) a b (by unfold watches Two;decide)).meets
  · exact (h.paired_watch z k r t (by decide : q0 ≠ q3) c d (by unfold watches Two;decide)).meets
  exact (h.paired_watch z k r t (by decide : q1 ≠ q3) c d (by unfold watches Two;decide)).meets

end Frontier

end Xinghan.Plane
