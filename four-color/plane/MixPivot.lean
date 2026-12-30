import MixRechoose

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I J : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {M : D → Bool} {r s t : D → Pairing.Bit}

open Pairing


variable {a b : ℚ}

variable {S T : Set (Site G)}

variable {d m : ℕ}

def crossesCut (G : Hypermap D) (S : Set (Site G)) (x : D) :=
  exiting G S x ∨ exiting G S (G.edge x)

lemma blocked_on (l : Integral (net h) v) (s : idle h v S = 0)
    (b : crossesCut G S x) : v x = 1 := by
  rcases b with r|r
  · exact idle_zero l s x r
  exact (l.symm x).symm.trans (idle_zero l s _ r)

lemma unique_on (l : Integral (net h) v) (e : cut (net h) v U = 1)
    (i : exiting G U x) (j : exiting G U y) (b : v x = 1) (c : v y = 1) : x = y := by
  obtain ⟨z,t⟩ := pick_one (P:=(net h).out U) l e
  have g : x = z := by
    by_contra n
    exact one_ne_zero (b.symm.trans (t.rest x i n))
  have m : y = z := by
    by_contra n
    exact one_ne_zero (c.symm.trans (t.rest y j n))
  exact g.trans m.symm

theorem thin_contact (p : Bottleneck h u U) (q : Advance h u v)
    (s : idle h v S = 0) (i : exiting G U x) (j : exiting G U y)
    (b : crossesCut G S x) (c : crossesCut G S y) : x = y :=
  unique_on q.1.1 (q.2 _ p) i j (blocked_on q.1.1 s b) (blocked_on q.1.1 s c)

/-- A chosen port is the only possible intersection point for *every*
    new saturated cut, even as each new cut may have a different size. -/
theorem pivot (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (i : exiting G U x) :
    ∃ v, Advance h u v ∧ v x = 1 ∧
      ∀ S, idle h v S = 0 → ∀ y, exiting G U y → crossesCut G S y → y = x := by
  obtain ⟨v,q,b⟩ := rechoose hp g p x
  exact ⟨v,q,b,fun S s _ j c =>
    unique_on q.1.1 (q.2 _ p) j i (blocked_on q.1.1 s c) b⟩

end Marginal

end Xinghan.Plane
