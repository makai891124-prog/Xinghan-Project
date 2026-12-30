import PairExact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


def ThreadGoal : Prop :=
  ∀ {V : Type} (R : V → V → Prop) (S : Finset V), Drawn R → DoorData R S →
    (∀ x ∈ degreeFive R S, RingData R (friends R S x)) →
      ∃ x ∈ degreeFive R S, ∃ (f g : V → Quad) (t : Quad),
        ProperOn (omitAt R x) f ∧ ProperOn (omitAt R x) g ∧ ¬ThreadAt R x f g t

theorem threads_suffice (solution : ThreadGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨x,_,f,g,t,hf,hg,missing⟩ := solution R S z.drawn (recorded_data z)
    (fun _ hx => local_ring z hx)
  exact missing (all_threads z hf hg t)

theorem colours_of_signs (sol : SignGoal) (hr : Neighbours R) (hp : Drawn R) :
    CanUse R Quad := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest hp
  have no : G.Bridgeless := by
    rintro ⟨i,e⟩
    exact hr.diff _ _ (all_live hr h m i) ((h.region _ _).mpr e)
  exact read_faces h ((finite_iff.mp sol) G ⟨h.planar,no⟩)

theorem thread_iff : ThreadGoal ↔ SignGoal := by
  refine ⟨threads_suffice,?_⟩
  intro sol V R S hp h _
  obtain ⟨f,hf⟩ := colours_of_signs sol h.simple hp
  have pos : 0 < (degreeFive R S).card := lt_of_lt_of_le
    (Nat.add_pos_left (by decide : 0 < 12) _) h.many
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  have he : ProperOn (omitAt R x) f := fun _ _ e => hf _ _ e.2.2
  exact ⟨x,hx,f,f,f x,he,he,(pair_exact h.simple h.names he he (f x)).mpr
    ⟨f,hf,rfl,fun _ _ => Or.inl rfl⟩⟩

theorem real_plane_of_threads (solution : ThreadGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (threads_suffice solution)

end Xinghan.Plane
