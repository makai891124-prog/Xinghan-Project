import DiskSigns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

omit [Fintype I] in
lemma wrap_le (_z : DiskOrder P) (e : P i j) (a : ¬opens P i) : j ≤ i :=
  le_of_not_gt fun t => a ⟨j,t,e⟩

omit [Fintype I] in
lemma outside_link (z : DiskOrder P) (e : P i j) (ik : i < k) (kj : k < j)
    (f : P k l) (t : l ≤ i ∨ j ≤ l) : P i k := by
  rcases t with t|t
  · rcases t.eq_or_lt with rfl|t
    · exact z.eqv.symm f
    · exact z.eqv.trans (z.eqv.symm (z.flat t ik kj (z.eqv.symm f) e)) (z.eqv.symm f)
  · rcases t.eq_or_lt with rfl|t
    · exact z.eqv.trans e (z.eqv.symm f)
    · exact z.flat ik kj t e f

omit [Fintype I] in
lemma inner_whole (z : DiskOrder P) (e : Hop P i j) :
    whole P (fun k => k < j ∧ ¬ k ≤ i) := by
  intro k l f a
  have t := lt_of_not_ge a.2
  exact ⟨lt_of_not_ge (fun r => e.gap t a.1 (outside_link z e.same t a.1 f (.inr r))),
    fun r => e.gap t a.1 (outside_link z e.same t a.1 f (.inl r))⟩

omit [Fintype I] in
lemma outer_whole (z : DiskOrder P) (e : P i j) (a : ¬opens P i) (b : ¬shuts P j) :
    whole P (fun k => k ≤ i ∧ ¬ k < j) := by
  intro k l f d
  have t := le_of_not_gt d.2
  have ends (r : P j l) : l ≤ i ∧ ¬l < j :=
    ⟨le_of_not_gt fun y => a ⟨l,y,z.eqv.trans e r⟩,fun y => b ⟨l,y,z.eqv.symm r⟩⟩
  rcases t.eq_or_lt with rfl|s
  · exact ends f
  rcases d.1.eq_or_lt with rfl|r
  · exact ends (z.eqv.trans (z.eqv.symm e) f)
  by_cases u : l ≤ i ∧ ¬l < j
  · exact u
  have v : l ≤ j ∨ i ≤ l := by
    by_cases q : l ≤ i
    · exact .inl (le_of_lt (Classical.byContradiction fun p => u ⟨q,p⟩))
    · exact .inr (lt_of_not_ge q).le
  exact ends (z.eqv.trans (outside_link z (z.eqv.symm e) s r f v) f)

lemma transport_pulse (z : DiskOrder Q) (s : evenBlocks P Q) (e : Turn Q i j) :
    rightPulse P i = leftPulse P j := by
  unfold rightPulse leftPulse
  rcases e with e|⟨e,a,b⟩
  · rw [pulse_diff (S:=fun k => k ≤ i) (T:=fun k => k < j)
      (fun _ t => lt_of_le_of_lt t e.lt) P,s _ (inner_whole z e),mul_one]
  · rw [pulse_diff (S:=fun k => k < j) (T:=fun k => k ≤ i)
      (fun _ t => le_trans t.le (wrap_le z e a)) P,s _ (outer_whole z e a b),mul_one]

structure Resonates (P Q : I → I → Prop) : Prop where
  even : evenBlocks P Q
  bands : ∀ ⦃i j⦄, Q i j → bandSign P i = bandSign P j

lemma transfer_flags (z : DiskOrder Q) (h : Resonates P Q) (e : Turn Q i j) :
    opens P i ↔ shuts P j := by
  have q := h.bands (turn_same e)
  rw [band_right,transport_pulse z h.even e,bandSign] at q
  apply glow_inj
  have r : leftPulse P j * leftPulse P j = 1 := pulse_square P _
  have w := congrArg (fun x => leftPulse P j * x) q
  simpa only [←mul_assoc,r,one_mul] using w

end Xinghan.Plane
