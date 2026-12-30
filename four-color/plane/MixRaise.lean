import MixBest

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

def Thin (h : G.PlainCubic) (u : D → ℚ) (S : Set (Site G)) :=
  ∀ T, Bottleneck h u T → ∀ x y, exiting G T x → exiting G T y →
    crossesCut G S x → crossesCut G S y → x = y

def CanBlock (h : G.PlainCubic) (S : Set (Site G)) :=
  ∃ v, Admissible h v ∧ Bottleneck h v S

def NetSmall (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) :=
  ∃ B : Finset D, (∀ x ∈ B, u x = 1) ∧ B.card < borderSize G U ∧
    ∀ S, CanBlock h S → borderSize G S ≤ borderSize G U →
      Thin h u S → ∃ x ∈ B, crossesCut G S x

lemma strict_price {m n : ℕ} (z : 3 ≤ m) (t : m < n) : price m < price n := by
  have x : (3:ℚ) ≤ m := by exact_mod_cast z
  have y : (m:ℚ) < n := by exact_mod_cast t
  rw [price,price,div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem raise_share (hp : G.PlanarBridgeless) (g : Admissible h u)
    (p : Bottleneck h u U) (e : NetSmall h u U) :
    ∃ v a, Advance h u v ∧ Share h v a ∧ price (borderSize G U) < a := by
  obtain ⟨B,b,r,t⟩ := e
  obtain ⟨v,q,f⟩ := skip_below hp g p B b r
  have z := three_edges h hp p.odd
  rcases bottleneck_or_third hp q.1.1 with ⟨S,k⟩|c
  · refine ⟨v,_,q,attain_price hp q.1.1 k,strict_price z ?_⟩
    by_contra! j
    obtain ⟨x,l,a⟩ := t S ⟨v,q.1,k⟩ j (fun _ i _ _ => thin_contact i q k.shut)
    exact f _ k.shut _ l a
  exact ⟨v,_,q,c,price_lt z⟩

theorem small_implies_four (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (e : ∀ u U, Best h u U → NetSmall h u U) : G.FourColorable := by
  by_contra n
  obtain ⟨u,U,k⟩ := best_exists h hp n
  obtain ⟨B,b,r,t⟩ := e u U k
  obtain ⟨v,S,q,s,j,f,l⟩ := best_exit hp n k B b r
  obtain ⟨x,i,a⟩ := t S ⟨v,q.1,s⟩ j l
  exact f x i a

end Marginal

end Xinghan.Plane
