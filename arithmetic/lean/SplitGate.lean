import MixedCore
import Layers
namespace Xinghan.Voltage
open Finset Parity Mixed
variable {N j : ℕ} {w : ℕ →₀ ℚ} {A B : Pattern}

def apart (N : ℕ) (A B : Pattern) :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, N < (a*b)^2

theorem split_pulse (h : apart N A B) {d : ℕ} (hd : d ≠ 1)
    (hs : Squarefree d) (hl : d^2 ≤ N) :
    pulse d.primeFactors (A∪B) = pulse d.primeFactors A + pulse d.primeFactors B := by
  have he : d.primeFactors ≠ ∅ := by
    intro ee
    have eq := Nat.prod_primeFactors_of_squarefree hs
    rw [ee,prod_empty] at eq
    exact hd eq.symm
  have ha : d.primeFactors ⊆ A∪B → d.primeFactors ⊆ A ∨ d.primeFactors ⊆ B := by
    intro hu
    by_contra! bad
    obtain ⟨b,hb,nb⟩ := not_subset.mp bad.1
    obtain ⟨a,ha,na⟩ := not_subset.mp bad.2
    have aa := (mem_union.mp (hu ha)).resolve_right na
    have bb := (mem_union.mp (hu hb)).resolve_left nb
    have ne : a ≠ b := by rintro rfl;contradiction
    have aux : {a,b} ⊆ d.primeFactors := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact ha
      · rw [mem_singleton.mp ht];exact hb
    have ht := subsetCost aux (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    rw [prod_pair ne,Nat.prod_primeFactors_of_squarefree hs] at ht
    exact (h.2 a aa b bb).not_ge (ht.trans hl)
  have hn : d.primeFactors ⊆ A → ¬ d.primeFactors ⊆ B := by
    intro a b
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
    exact disjoint_left.mp h.1 (a hu) (b hu)
  by_cases e : d.primeFactors ⊆ A∪B
  · rcases ha e with a|b
    · simp [pulse,e,a,hn a]
    · simp [pulse,e,b,show ¬d.primeFactors ⊆ A from fun a => hn a b]
  · have a : ¬d.primeFactors ⊆ A := fun hh => e (hh.trans subset_union_left)
    have b : ¬d.primeFactors ⊆ B := fun hh => e (hh.trans subset_union_right)
    simp [pulse,e,a,b]

theorem split_eval (hw : allowed N w) (h : apart N A B) :
    readout w (A∪B) = readout w A + readout w B - 1 := by
  have u : ∀ d ∈ w.support.erase 1, (-w d)*pulse d.primeFactors (A∪B) =
      (-w d)*pulse d.primeFactors A + (-w d)*pulse d.primeFactors B := by
    intro d hd
    obtain ⟨he,hg⟩ := mem_erase.mp hd
    rw [split_pulse h he (hw.2 d hg).2.1 (hw.2 d hg).1,mul_add]
  rw [readout,readout,readout,sum_congr rfl u,sum_add_distrib]
  ring

/-- Each physical row is used once, with one chosen split. The empty
piece is allowed and is always at a terminal. -/
structure Diagram (N j k : ℕ) where
  R : Finset ℕ
  node : Fin (k+1) → Pattern
  left : ℕ → Fin (k+1)
  right : ℕ → Fin (k+1)
  origin : node 0 = ∅
  live : R ⊆ activeRows N j
  label : ∀ p ∈ R, lab N p = node (left p) ∪ node (right p)
  split : ∀ p ∈ R, apart N (node (left p)) (node (right p))

namespace Diagram
variable {k : ℕ} (D : Diagram N j k)
abbrev Side (k : ℕ) := Fin (k+1) × Bool

def start (p : ℕ × Bool) : Side k := (D.left p.1,p.2)
def finish (p : ℕ × Bool) : Side k := (D.right p.1,!p.2)
def arcs := D.R ×ˢ (univ : Finset Bool)
def voltage (w : ℕ →₀ ℚ) (v : Side k) :=
  if v.2 then readout w (D.node v.1) else 1 - readout w (D.node v.1)

theorem identity (hw : allowed N w) :
    diss D.arcs D.start D.finish (D.voltage w) = 2*energy N D.R w := by
  have ht (p : ℕ) (hp : p ∈ D.R) (b : Bool) :
      (D.voltage w (D.start (p,b)) - D.voltage w (D.finish (p,b)))^2 =
      (residual N w p)^2 := by
    rw [raw_value (D.live hp) hw,D.label p hp,split_eval hw (D.split p hp)]
    cases b <;> simp [start,finish,voltage] <;> ring
  rw [diss,arcs,sum_product,energy,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [ht p hp]
  simp [residual]

end Diagram
end Xinghan.Voltage
