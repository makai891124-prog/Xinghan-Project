import MixSkip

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

structure Best (h : G.PlainCubic) (u : D → ℚ) (U : Set (Site G)) : Prop where
  ok : Admissible h u
  witness : Bottleneck h u U
  best : ∀ v, Admissible h v → ∀ S, Bottleneck h v S → borderSize G S ≤ borderSize G U

lemma failure_blocks (hp : G.PlanarBridgeless) (fail : ¬G.FourColorable)
    (g : Integral (net h) u) : ∃ U, Bottleneck h u U :=
  (bottleneck_or_third hp g).resolve_right
    (fun b => fail ((graph_iff_share h hp).mpr ⟨u,g,b⟩))

theorem best_exists (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (fail : ¬G.FourColorable) : ∃ u U, Best h u U := by
  obtain ⟨v,g,_,t⟩ := positive_edge (thirds_on_plane h hp)
  obtain ⟨S,b⟩ := failure_blocks hp fail g
  let F := Finset.univ.filter (fun T : Set (Site G) => ∃ w, Admissible h w ∧ Bottleneck h w T)
  have e : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,⟨g,t⟩,b⟩
  obtain ⟨U,r,q⟩ := Finset.exists_max_image F (borderSize G) ⟨_,e⟩
  obtain ⟨u,k,p⟩ := (Finset.mem_filter.mp r).2
  exact ⟨u,U,k,p,fun w l T a => q T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,l,a⟩)⟩

theorem best_exit (hp : G.PlanarBridgeless) (fail : ¬G.FourColorable)
    (k : Best h u U) (B : Finset D) (old : ∀ x ∈ B, u x = 1)
    (r : B.card < borderSize G U) :
    ∃ v S, Advance h u v ∧ Bottleneck h v S ∧ borderSize G S ≤ borderSize G U ∧
      (∀ x ∈ B, ¬ crossesCut G S x) ∧
      ∀ T, Bottleneck h u T → ∀ x y, exiting G T x → exiting G T y →
        crossesCut G S x → crossesCut G S y → x = y := by
  obtain ⟨v,q,f⟩ := skip_below hp k.ok k.witness B old r
  obtain ⟨S,b⟩ := failure_blocks hp fail q.1.1
  exact ⟨_,_,q,b,k.best _ q.1 _ b,f S b.shut,
    fun _ p _ _ => thin_contact p q b.shut⟩

end Marginal

end Xinghan.Plane
