import RimProbeDialPass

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

def loopTick (n : ℕ) : Time := ⟨n%10,Nat.mod_lt _ (by decide)⟩

lemma tick_succ (n : ℕ) : loopTick (n+1) = loopTick n + 1 := by
  apply Fin.ext
  simp only [loopTick,Fin.val_add,Fin.val_one]
  omega

def dialRun (T : Tables V) (p y : Fin 5 → V) (x : V) (β : Fin 5 → Bool)
    (B : ℕ → V → Hue) : Prop :=
  ∀ n : ℕ, B n ∈ timed T p y β (loopTick n) ∧ pulse (B n) (B (n+1)) x

theorem FiveViews.run_start (h : FiveViews E p y T)
    (r : f ∈ orbitRows T p y 0 β) (x : V) :
    ∃ B, B 0 = f ∧ dialRun T p y x β B := by
  have w : ∀ (n : ℕ) u, ∃ v, u ∈ timed T p y β (loopTick n) →
      v ∈ timed T p y β (loopTick (n+1)) ∧ pulse u v x := by
    intro n u
    by_cases d : u ∈ timed T p y β (loopTick n)
    · obtain ⟨v,a,b⟩ := h.pass_tick (loopTick n) d x
      exact ⟨v,fun _ => ⟨by rwa [tick_succ],b⟩⟩
    exact ⟨u,fun e => (d e).elim⟩
  choose turn step using w
  let B : ℕ → V → Hue := fun n => Nat.rec f (fun i v => turn i v) n
  have c (n : ℕ) : B n ∈ timed T p y β (loopTick n) := by
    induction n with
    | zero => exact r
    | succ n ih => exact (step n _ ih).1
  exact ⟨B,rfl,fun n => ⟨c n,(step n _ (c n)).2⟩⟩

def agreeTwo (f g : V → Hue) (x : V) :=
  ∀ v, v ≠ x → (f v = q1 ↔ g v = q1) ∧ (f v = q2 ↔ g v = q2)

lemma pulse_end {w : V → Hue} (d : pulse f g x) (k : agreeTwo g w x) :
    pulse f w x := fun v n =>
  ⟨(d v n).1.trans (k v n).1,(d v n).2.trans (k v n).2⟩

end Frontier

end Xinghan.Plane
