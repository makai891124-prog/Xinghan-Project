import MixThreeColours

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

omit [Fintype D] in
lemma chosen_bits (M : D → Bool) : chosen (bitsQ M) = M := by
  funext x
  cases t : M x <;> simp [chosen,bitsQ,t]

theorem graph_iff_share (h : G.PlainCubic) (hp : G.PlanarBridgeless) :
    G.FourColorable ↔ ∃ u, Integral (net h) u ∧ Share h u (1/3) := by
  rw [tait_iff hp.planar h]
  constructor
  · rintro ⟨a,t⟩
    have g := of_perfect h hp (selected_perfect t)
    exact ⟨_,g,(share_colours hp g).mpr ⟨a,t,(chosen_bits _).symm⟩⟩
  rintro ⟨u,g,b⟩
  obtain ⟨a,t,_⟩ := (share_colours hp g).mp b
  exact ⟨a,t⟩

lemma price_mono {m n : ℕ} (z : 3 ≤ m) (d : m ≤ n) : price m ≤ price n := by
  have x : (3:ℚ) ≤ m := by exact_mod_cast z
  have y : (m:ℚ) ≤ n := by exact_mod_cast d
  rw [price,price,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma finite_ceiling (hp : G.PlanarBridgeless) (g : Integral (net h) u)
    (v : Share h u a) (b : price (Fintype.card D + 3) < a) : Share h u (1/3) := by
  refine (full_share hp g).mpr ?_
  intro S o e
  have p := (ceiling hp g v.1 v.2.1).mp v _ o e
  have k : borderSize G S ≤ Fintype.card D + 3 := by
    rw [borderSize,Finset.sum_boole,Nat.cast_id]
    exact le_trans (Finset.card_le_univ _) (by omega)
  exact b.not_ge (p.trans (price_mono (three_edges h hp o) k))

def ThirdGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (G : Hypermap E),
    G.PlanarBridgeless → ∀ h : G.PlainCubic,
    ∀ b : ℚ, b < 1/3 → ∃ u a, Integral (net h) u ∧ Share h u a ∧ b < a

theorem third_iff : ThirdGoal ↔ SignGoal := by
  constructor
  · intro sol E _ _ G hp h
    obtain ⟨u,a,g,v,b⟩ := sol G hp h _ (price_lt (m:=Fintype.card E + 3) (by omega))
    exact (signs_iff hp.planar h).mpr ((graph_iff_share h hp).mpr
      ⟨u,g,finite_ceiling hp g v b⟩)
  intro sol E _ _ G hp h b q
  obtain ⟨u,g,e⟩ := (graph_iff_share h hp).mp ((signs_iff hp.planar h).mp (sol G hp h))
  exact ⟨u,_,g,e,q⟩

open FourColor.RealPlane

theorem real_plane_of_third (sol : ThirdGoal) :
    ∀ m : Map, SimpleMap m → ColorableWith 4 m :=
  real_plane_of_signs (third_iff.mp sol)

end Marginal

end Xinghan.Plane
