import RimProbeTripleDichotomy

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

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

def inkSum (a b c : Hue) : Hue :=
  (Bool.xor (Bool.xor a.1 b.1) c.1, Bool.xor (Bool.xor a.2 b.2) c.2)

lemma sum_a : ∀ a b c : Hue, a = inkSum a b c → b = c := by decide
lemma sum_b : ∀ a b c : Hue, b = inkSum a b c → a = c := by decide
lemma sum_c : ∀ a b c : Hue, c = inkSum a b c → a = b := by decide
lemma sum_three : ∀ a : Hue, inkSum a a a = a := by decide

def steadyInk (a b : Hue) := a.2 = b.2

lemma steady_by_two : ∀ a b : Hue, (a = q1 ↔ b = q1) → (a = q3 ↔ b = q3) →
    steadyInk a b := by unfold steadyInk; decide

lemma sum_snd {a b c : Hue} (e : steadyInk a b) (f : steadyInk a c) :
    (inkSum a b c).2 = a.2 := by
  change Bool.xor (Bool.xor a.2 b.2) c.2 = a.2
  rw [← e,← f]
  cases a.2 <;> rfl

lemma sum_flip : ∀ a b c d e f : Bool, a ≠ d → b ≠ e → c ≠ f →
    Bool.xor (Bool.xor a b) c ≠ Bool.xor (Bool.xor d e) f := by decide

theorem inkSum_ne {a b c d e f : Hue}
    (l : steadyInk a b) (r : steadyInk a c) (m : steadyInk d e) (n : steadyInk d f)
    (u : a ≠ d) (v : b ≠ e) (w : c ≠ f) : inkSum a b c ≠ inkSum d e f := by
  intro h
  have t : a.2 = d.2 := (sum_snd l r).symm.trans
    ((congrArg Prod.snd h).trans (sum_snd m n))
  exact sum_flip a.1 b.1 c.1 d.1 e.1 f.1
    (fun q => u (Prod.ext q t))
    (fun q => v (Prod.ext q (l.symm.trans (t.trans m))))
    (fun q => w (Prod.ext q (r.symm.trans (t.trans n)))) (congrArg Prod.fst h)
end Frontier

end Xinghan.Plane
