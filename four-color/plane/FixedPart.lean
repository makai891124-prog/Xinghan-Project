import MaskRepair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
variable {g : V → Hue}

lemma pair_agree {a b c d : Hue} (h : a = white ∨ a = red) (q : b = white ∨ b = red)
    (r : c = white ∨ c = red)
    (ab : a ≠ b) (cd : c ≠ d) (e : b = d) : a = c := by
  subst d
  rcases q with rfl|rfl
  · exact (h.resolve_left ab).trans (r.resolve_left cd).symm
  · exact (h.resolve_right ab).trans (r.resolve_right cd).symm

lemma force_along (a₁ : unlike E f) (a₂ : unlike E g)
    (p : ∀ y, Kempe.Two f white red y → Kempe.Two g white red y)
    (r : colourRoute E a b red f) (e : f b = g b) : f a = g a := by
  induction r with
  | start => exact e
  | @step y z w t u ih =>
    have d (c : V → Hue) (h : unlike E c) : c y ≠ c z :=
      t.elim (fun q => h (y,z) q) (fun q => (h (z,y) q).symm)
    exact ih (pair_agree w.ends u (p _ w.ends) (d _ a₁) (d _ a₂) e)

lemma uniform_bias (t : T.Nonempty) (p : ∀ g ∈ T, g a = u) (h : u = white ∨ u = red) :
    bias a T ≠ 0 := by
  have same (v : Hue) (e : v = u) : siteCount T a v = T.card := by
    rw [siteCount,Finset.filter_true_of_mem (fun g m => (p _ m).trans e.symm)]
  have diff (v : Hue) (e : v ≠ u) : siteCount T a v = 0 := by
    have q : T.filter (fun g => g a = v) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro g m
      obtain ⟨s,r⟩ := Finset.mem_filter.mp m
      exact e (r.symm.trans (p _ s))
    rw [siteCount,q,Finset.card_empty]
  have pos := Finset.card_pos.mpr t
  rw [bias]
  rcases h with rfl|rfl
  · rw [same white rfl,diff red (by decide)]
    omega
  · rw [diff white (by decide),same red rfl]
    omega

variable [Fintype V]

/-- If all positions of the complementary pair have been specified, any
    path in that pair fixes the sign of every row in the same part. -/
theorem read_full_part (p : thirdRow x i b Z M f) (h : unlike E f)
    (r : colourRoute E a b red f) :
    thirdCoeff E x i a b (fun _ => True) (shaded f) ≠ 0 := by
  rw [←third_identity,thirdSignal,maskedBias]
  have d : thirdRow x i b (fun _ => True) (shaded f) f :=
    ⟨p.1,p.2.1,p.2.2.1,fun _ _ => Iff.rfl⟩
  refine uniform_bias (u:=f a) ⟨f,third_rows_iff.mpr ⟨h,d⟩⟩ ?_ (Kempe.reverse_link r).ends.symm
  intro g m
  obtain ⟨t,q⟩ := third_rows_iff.mp m
  apply Eq.symm
  apply force_along h t _ r (p.2.2.1.trans q.2.2.1.symm)
  intro y a
  exact same_shaded.mp (mt (q.2.2.2 y trivial).mp (same_shaded.mpr a))

theorem all_masks_iff (E : Finset (V × V)) (x i a b : V) :
    (∃ M, thirdCoeff E x i a b (fun _ => True) M ≠ 0) ↔
    ∃ f, unlike E f ∧ f x = black ∧ f i = black ∧ f b = white ∧ colourRoute E a b red f := by
  constructor
  · rintro ⟨M,t⟩
    obtain ⟨f,h,p,r⟩ := coefficient_path t
    exact ⟨f,h,p.1,p.2.1,p.2.2.1,r⟩
  · rintro ⟨f,h,s,t,v,r⟩
    exact ⟨_,read_full_part (x:=x) (i:=i) (M:=shaded f) (Z:=fun _ => True)
      ⟨s,t,v,fun _ _ => Iff.rfl⟩ h r⟩

end Xinghan.Plane
