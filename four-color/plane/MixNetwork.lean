import JoinSpokes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}


/-- Each unoriented edge has two slots. A contraction may leave a
    zero-weight edge with two equal endpoints. -/
structure Network (D V : Type) where
  src : D → V
  rev : D → D
  undo : Involutive rev

variable {L : Network D V}

def Network.dst (L : Network D V) (x : D) := L.src (L.rev x)

lemma Network.back (L : Network D V) (x : D) : L.dst (L.rev x) = L.src x := by
  rw [Network.dst,L.undo]

def Network.out (L : Network D V) (S : Set V) (x : D) :=
  L.src x ∈ S ∧ L.dst x ∉ S

variable [Fintype D]

def cut (L : Network D V) (w : D → ℚ) (S : Set V) : ℚ :=
  ∑ x, if L.out S x then w x else 0

def mass (L : Network D V) (w : D → ℚ) (i : V) : ℚ :=
  ∑ x, if L.src x = i then w x else 0

structure UnitLoad (L : Network D V) (w : D → ℚ) : Prop where
  nn : ∀ x, 0 ≤ w x
  symm : ∀ x, w (L.rev x) = w x
  loop : ∀ x, L.src x = L.dst x → w x = 0
  vertex : ∀ i, mass L w i = 1

structure Feasible (L : Network D V) (w : D → ℚ) : Prop extends UnitLoad L w where
  lower : ∀ S : Set V, Odd S.ncard → 1 ≤ cut L w S

structure Integral (L : Network D V) (w : D → ℚ) : Prop extends UnitLoad L w where
  binary : ∀ x, w x = 0 ∨ w x = 1

def Uses (w u : D → ℚ) := ∀ x, u x ≠ 0 → 0 < w x

lemma rev_sum (L : Network D V) (u : D → ℚ) :
    (∑ x, u (L.rev x)) = ∑ x, u x :=
  Fintype.sum_bijective L.rev L.undo.bijective _ _ (fun _ => rfl)

lemma cut_compl (p : UnitLoad L w) (S : Set V) : cut L w Sᶜ = cut L w S := by
  unfold cut
  rw [←rev_sum L (fun x => if L.out Sᶜ x then w x else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have t : L.out Sᶜ (L.rev x) ↔ L.out S x := by
    simp [Network.out,Network.dst,L.undo x,and_comm]
  rw [p.symm]
  by_cases e : L.out S x
  · rw [ite_eq_left (t.mpr e),ite_eq_left e]
  rw [ite_eq_right (mt t.mp e),ite_eq_right e]

lemma cut_one (p : UnitLoad L w) (i : V) : cut L w {i} = 1 := by
  rw [←p.vertex i]
  unfold cut mass
  apply Finset.sum_congr rfl
  intro x _
  by_cases k : L.src x = i
  · by_cases d : L.dst x = i
    · simp [p.loop x (k.trans d.symm)]
    simp [Network.out,k,d]
  simp [Network.out,k]

end Marginal

end Xinghan.Plane
