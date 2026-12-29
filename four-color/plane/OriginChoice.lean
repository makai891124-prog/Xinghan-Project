import PatchGrow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D}


def fromFace (G : Hypermap D) (r : D) (x : D) : D :=
  if G.gcomp r x then r else anchor G x

theorem face_origins (G : Hypermap D) (r : D) : Origins G (fromFace G r) := by
  constructor
  · intro x
    unfold fromFace
    split
    · assumption
    · exact (basic_origins G).localTo _
  · intro x y h
    have eq : G.gcomp r x ↔ G.gcomp r y :=
      ⟨fun e => connect_trans e h,fun e => connect_trans e (G.glinkC _ _ h)⟩
    unfold fromFace
    simp only [eq,anchor_eq h]

/-- Any selected face can belong to the spanning colour class. -/
theorem chosen_origin (h : G.Plain) (hc : G.FourColorable) (r : D) :
    ∃ f, G.Coloring f ∧ Spans G (blank f) ∧ f r = Color0 := by
  obtain ⟨k,hk⟩ := hc
  let u := transposeZero (k r) ∘ k
  have hu : G.Coloring u := G.coloring_inj (swap_inj _) hk
  obtain ⟨f,hf,span,agree⟩ := anchored_patch h (face_origins G r) hu
  have hr : inside G u (fromFace G r) r := by
    unfold inside fromFace
    rw [ite_eq_left (show G.gcomp r r from connect_refl _)]
  exact ⟨f,hf,span,(agree _ hr).trans (by simp [u,transposeZero])⟩

theorem pinned_iff (hp : G.Planar) (h : G.PlainCubic) (r : D) :
    G.FourColorable ↔ ∃ b u, Pins G b ∧ b r = true ∧ Spans G b ∧
        Flux G b u ∧ Balanced G b u := by
  constructor
  · intro hc
    obtain ⟨f,hf,span,zero⟩ := chosen_origin h.plain hc r
    exact ⟨_,_,chosen hf,by simp [blank,zero],span,oriented hf h,balanced_polar hf h⟩
  · rintro ⟨_,_,hb,_,_,hu,good⟩
    exact colour_pins hp h hb hu good

/-- The empty map remains included, so this formulation does not require
    the existence of a dart to use as origin. -/
def ForestGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
  H.PlanarBridgeless → H.PlainCubic →
    ∃ b u, Pins H b ∧ Spans H b ∧ Flux H b u ∧ Balanced H b u

theorem forest_goal : ForestGoal ↔ BalanceGoal := by
  constructor
  · intro solve E _ _ H hg h
    obtain ⟨b,u,hb,_,hu,good⟩ := solve H hg h
    exact ⟨b,u,hb,hu,good⟩
  · intro solve E _ _ H hg h
    exact (spanning_iff hg.planar h).mp ((pin_iff hg.planar h).mpr (solve H hg h))

theorem real_plane_of_forest (solution : ForestGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_balance (forest_goal.mp solution)

end Xinghan.Plane
