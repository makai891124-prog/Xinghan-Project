import SingleFace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


/-- No global colouring or failure is assumed. Only the ability to prescribe
    one coincident pair after omitting a single site is assumed here. -/
structure DoorData (R : V → V → Prop) (S : Finset V) : Prop where
  simple : Neighbours R
  names : CoversNames R S
  low : ∀ x ∈ S, 5 ≤ (friends R S x).card
  many : 12 + (∑ x ∈ S, ((friends R S x).card - 6)) ≤ (degreeFive R S).card
  eachPair : ∀ x ∈ S, ∀ a ∈ friends R S x, ∀ b ∈ friends R S x,
    a ≠ b → ¬R a b → ∃ f : V → Quad, ProperOn (omitAt R x) f ∧ f a = f b

lemma recorded_data {S : Finset V} (z : CriticalNet R S) : DoorData R S :=
  ⟨z.simple,z.names,fun _ hx => at_least_five z hx,twelve_sites z,
    fun _ hx _ ha _ hb ne gap => on_identification z hx ha hb ne gap⟩

def ExitAt (G : Hypermap D) (k : D → V) (R : V → V → Prop) (x : V) : Prop :=
  ∃ (f : V → Quad) (q : Fifth → Fifth), ProperOn (omitAt R x) f ∧
    Injective q ∧ q 0 = 0 ∧ ∀ i j, ¬Passage G (q ∘ singleFace k x f) i j

def DoorGoal : Prop :=
  ∀ {V D : Type} [Fintype D] (G : Hypermap D) (k : D → V)
    (R : V → V → Prop) (S : Finset V), Drawing G k R → Economical G R →
    DoorData R S → ∃ x ∈ degreeFive R S, ExitAt G k R x

theorem doors_suffice (solution : DoorGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨E,fe,H,k,hd,m⟩ := cheapest z.drawn
  obtain ⟨x,_,f,q,hf,hq,hz,no⟩ := solution H k R S hd m (recorded_data z)
  obtain ⟨i,j,_,_,pass⟩ := lock_order z hd m hf hq hz
  exact no i j pass

def moveOne (a : Quad) (i : Fifth) :=
  if i = a.succ then (1 : Fifth) else if i = 1 then a.succ else i

lemma name_change : ∀ a : Quad, moveOne a 0 = 0 ∧ moveOne a a.succ = 1 ∧
    (∀ i j, moveOne a i = moveOne a j → i = j) := by
  unfold moveOne
  decide

variable [Fintype D] {S : Finset V}

theorem actual_exit (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    (c : CanUse R Quad) (x : V) : ExitAt G k R x := by
  obtain ⟨f,hf⟩ := c
  obtain ⟨hz,ho,eq⟩ := name_change (f x)
  have inj : Injective (moveOne (f x)) := fun _ _ => eq _ _
  refine ⟨f,moveOne (f x),fun i j t => hf _ _ t.2.2,inj,hz,?_⟩
  rintro i j ⟨h0,_,h1,_⟩
  have e := (single_test k x f i).mp (inj (h0.trans hz.symm))
  have near := all_live hr h m i
  rw [e] at near
  have p := inj (h1.trans ho.symm)
  rw [singleFace,ite_eq_right (hr.diff _ _ near).symm] at p
  exact hf _ _ near (Fin.succ_inj.mp p.symm)

theorem door_iff : DoorGoal ↔ SignGoal := by
  refine ⟨doors_suffice,?_⟩
  intro sol V D ft G k R S h m input
  have no : G.Bridgeless := by
    rintro ⟨i,e⟩
    exact input.simple.diff _ _ (all_live input.simple h m i) ((h.region _ _).mpr e)
  have c := read_faces h ((finite_iff.mp sol) G ⟨h.planar,no⟩)
  have pos : 0 < (degreeFive R S).card := lt_of_lt_of_le
    (Nat.add_pos_left (by decide : 0 < 12) _) input.many
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  exact ⟨x,hx,actual_exit input.simple h m c x⟩

theorem real_plane_of_doors (solution : DoorGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (doors_suffice solution)

end Xinghan.Plane
