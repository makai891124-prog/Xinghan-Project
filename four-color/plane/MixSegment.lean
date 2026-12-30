import MixTwoSlots

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


def changes (G : Hypermap D) (p : I → D) (v : D → ℚ) (W : Set (Site G)) (i : I) :=
  site G (p i) ∈ W ∧ v (p i) = 0

structure Segment (h : G.PlainCubic) (U : Set (Site G)) (p : I → D)
    (u v : D → ℚ) (W : Set (Site G)) (a b : I) : Prop where
  legal : Admissible h v
  shut : Shut (net h) u v U W
  ends : a ≠ b
  marks : ∀ i, changes G p v W i ↔ i = a ∨ i = b

def attainable (h : G.PlainCubic) (U : Set (Site G)) (p : I → D)
    (u : D → ℚ) (a b : I) := ∃ v W, Segment h U p u v W a b

lemma Segment.flip (t : Segment h U p u v W a b) : Segment h U p u v W b a :=
  ⟨t.legal,t.shut,t.ends.symm,fun i => (t.marks i).trans or_comm⟩

lemma marks_single (v' : Narrow h p v e) (W : Set (Site G)) (j : I) :
    changes G p v W j ↔ site G (p j) ∈ W ∧ j ≠ e := by
  by_cases n : j = e
  · simp [changes,n,v'.at_a]
  simp [changes,n,v'.rest j n]

def Exhausts (a b c d e : I) :=
  ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e

def Twin (h : G.PlainCubic) (U : Set (Site G)) (p : I → D)
    (u : D → ℚ) (a b c d : I) :=
  ∃ (v : D → ℚ) (W : Set (Site G)),
    Segment h U p u v W a b ∧ Segment h U p u v (U \ W) c d

end Marginal

end Xinghan.Plane
