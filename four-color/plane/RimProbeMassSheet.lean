import RimProbeMassTime

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {τ : Bool} {γ : Fin 5 → Bool}

def shadeRows (R : V → V → Prop) (S : Finset V) (x : V) (p q : Fin 5 → V)
    (β : Fin 5 → Bool) (τ : Bool) :=
  (clockRows R x p q β 0).filter (fun f => phaseBit R S x f = τ)

lemma shade_mem :
    f ∈ shadeRows R S x p q β τ ↔
    f ∈ clockRows R x p q β 0 ∧ phaseBit R S x f = τ := Finset.mem_filter

theorem FullFan.chronicle_run
    (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ clockRows R x p q β 0) :
    dialRun (holes R x) p (afterJoint q) x β (chronicle R x p f) :=
  fun n => ⟨(mem_clock.mp (h.in_book z k u n)).1,(h.clock_map z k (h.in_book z k u n)).2⟩

lemma clock_five (R : V → V → Prop) (x : V) (p q : Fin 5 → V) (β : Fin 5 → Bool) :
    clockRows R x p q β 5 = clockRows R x p q (oppositeBits β) 0 := by
  rfl

lemma clock_ten (R : V → V → Prop) (x : V) (p q : Fin 5 → V) (β : Fin 5 → Bool) :
    clockRows R x p q β 10 = clockRows R x p q β 0 := by
  rfl

theorem FullFan.shade_five
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ shadeRows R S x p q β τ) :
    chronicle R x p f 5 ∈ shadeRows R S x p q (oppositeBits β) (!τ) := by
  obtain ⟨r,s⟩ := shade_mem.mp u
  have w := h.phase_five z (h.chronicle_run z.toCriticalNet k r) 0
  exact shade_mem.mpr ⟨clock_five R x p q β ▸ h.in_book z.toCriticalNet k r 5,
    w.trans (congrArg Bool.not s)⟩

theorem FullFan.shade_ten
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (u : f ∈ shadeRows R S x p q β τ) :
    chronicle R x p f 10 ∈ shadeRows R S x p q β τ ∧ chronicle R x p f 10 ≠ f := by
  obtain ⟨r,s⟩ := shade_mem.mp u
  have v := h.chronicle_run z.toCriticalNet k r
  refine ⟨shade_mem.mpr ⟨?_,(h.phase_ten z v 0).trans s⟩,fun e => ?_⟩
  · exact clock_ten R x p q β ▸ h.in_book z.toCriticalNet k r 10
  apply h.no_ten_offset z v 0
  change agreeTwo (chronicle R x p f 10) f x
  rw [e]
  exact fun _ _ => ⟨Iff.rfl,Iff.rfl⟩
end Frontier

end Xinghan.Plane
