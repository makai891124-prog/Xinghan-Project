import TurnFlags

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

lemma along_hops (z : DiskOrder P) (h : Equivalence Q)
    (f : ∀ ⦃i j⦄, Hop P i j → Q i j) (r : P i j) : Q i j := by
  have ordered (b a : I) : a ≤ b → P a b → Q a b := by
    induction b using (Finite.wellFounded_of_trans_of_irrefl ((· < ·) : I → I → Prop)).induction generalizing a with
    | h b ih =>
      intro e t
      rcases e.eq_or_lt with g|g
      · exact g ▸ h.refl _
      obtain ⟨l,v⟩ := hop_to z ⟨a,g,t⟩
      have p := z.eqv.trans t (z.eqv.symm v.same)
      have w : a ≤ l := le_of_not_gt fun m => v.gap m g (z.eqv.symm p)
      exact h.trans (ih l v.lt a w p) (f v)
  rcases le_total i j with t|t
  · exact ordered _ _ t r
  · exact h.symm (ordered _ _ t (z.eqv.symm r))

theorem flags_suffice (z : DiskOrder Q)
    (p : ∀ ⦃i j⦄, Turn Q i j → (opens P i ↔ shuts P j)) : Resonates P Q := by
  have e := transported_even z p
  refine ⟨e,?_⟩
  intro i j r
  apply along_hops (Q:=fun u v => bandSign P u = bandSign P v) z
    ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ _ r
  intro a b h
  rw [band_right,transport_pulse z e (.inl h),bandSign,propext (p (.inl h))]

lemma self_resonates (z : DiskOrder P) : Resonates P P :=
  flags_suffice z (fun _ _ => turn_pair)

omit [Fintype I] in
lemma nested_hop (z : DiskOrder P) (h : Hop P i j) (s : i < k)
    (t : k < j) (d : Hop P k l) : l < j := by
  exact lt_of_not_ge fun q => h.gap s t (outside_link z h.same s t d.same (.inr q))

lemma first_difference (z : DiskOrder P) (_w : DiskOrder Q)
    (eo : ∀ k, opens Q k → opens P k)
    (g : ∀ ⦃b⦄, b < j → ∀ ⦃a⦄, Hop P a b → Hop Q a b)
    (h : Hop P i j) (d : Hop Q k j) : k ≤ i := by
  by_contra a
  obtain ⟨l,b⟩ := hop_from (eo _ (hop_start d))
  have e := nested_hop z h (lt_of_not_ge a) d.lt b
  exact d.gap b.lt e (g e b).same

lemma recover_hops (z : DiskOrder P) (w : DiskOrder Q)
    (eo : ∀ k, opens P k ↔ opens Q k) (ec : ∀ k, shuts P k ↔ shuts Q k) (j : I) :
    ∀ i, Hop P i j ↔ Hop Q i j := by
  induction j using (Finite.wellFounded_of_trans_of_irrefl ((· < ·) : I → I → Prop)).induction with
  | h j ih =>
    have start {a b : I} (p : Hop P a j) (q : Hop Q b j) : a = b := by
      exact le_antisymm
        (first_difference w z (fun k => (eo k).mp) (fun _ t _ => (ih _ t _).mpr) q p)
        (first_difference z w (fun k => (eo k).mpr) (fun _ t _ => (ih _ t _).mp) p q)
    intro i
    constructor
    · intro p
      obtain ⟨k,q⟩ := hop_to w ((ec _).mp (hop_end p))
      exact (start p q).symm ▸ q
    · intro q
      obtain ⟨k,p⟩ := hop_to z ((ec _).mpr (hop_end q))
      exact start p q ▸ p

theorem recover_disk (z : DiskOrder P) (w : DiskOrder Q)
    (eo : ∀ k, opens P k ↔ opens Q k) (ec : ∀ k, shuts P k ↔ shuts Q k) : P = Q := by
  funext i j
  exact propext ⟨along_hops z w.eqv (fun _ _ t => ((recover_hops z w eo ec _ _).mp t).same),
    along_hops w z.eqv (fun _ _ t => ((recover_hops z w eo ec _ _).mpr t).same)⟩

end Xinghan.Plane
