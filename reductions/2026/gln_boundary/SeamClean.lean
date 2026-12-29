import SeamGauge

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

open Classical

namespace Palette
variable {m : ℕ} {K : Type} [Field K] (p : Palette K)

lemma interior_zero {s : Side 0 m} {a : Word m} {u : State s}
    {U : Finset (Fin s.vertices)} (hf : Free s a u U) (v : Fin s.vertices)
    (hv : v ∈ U) (i : D) (hi : (heights (u v) i).val ≠ 1) :
    a (s.edgeAt v i) = 0 := by
  obtain ⟨e,b,he⟩ : ∃ e b, s.incidence (v,i) = .inr (e,b) := by
    cases he : s.incidence (v,i) with
    | inl j => exact Fin.elim0 j
    | inr eb => exact ⟨eb.1,eb.2,rfl⟩
  rw [Side.edgeAt,he]
  change a e = 0
  rcases hf.2 e with h0|h1
  · exact h0.2.2
  have ha : s.incidence.symm (.inr (e,b)) = (v,i) := by rw [← he,Equiv.symm_apply_apply]
  have ht : s.touches U e b := by simpa [Side.touches,Side.owner,ha] using hv
  exact (hi (by simpa [Side.ends,Side.readHeight,ha] using h1 b ht)).elim

lemma clean_rigid {s : Side 0 m} {a : Word m} (hc : s.Clean a)
    (u : State s) (U : Finset (Fin s.vertices)) (hu : U.Nonempty) : ¬Free s a u U := by
  intro hf
  obtain ⟨v,hv⟩ := hu
  have hs := Finite.injective_iff_surjective.mp (phase_bijective (u v))
  obtain ⟨i,hi⟩ := hs 0
  obtain ⟨j,hj⟩ := hs 2
  have h0 := interior_zero hf v hv i (by rw [hi]; decide)
  have h2 := interior_zero hf v hv j (by rw [hj]; decide)
  have he : i = j := hc _ _ h0 (h0.trans h2.symm)
  rw [he,hj] at hi
  exact (by decide : (2 : D) ≠ 0) hi

def feasible (s : Side 0 m) (a : Word m) : Finset (Layout s) :=
  Finset.univ.filter fun l => (options s a (fun _ => 0) l).Nonempty

lemma all_rigid {s : Side 0 m} {a : Word m} (hc : s.Clean a) :
    rigid s a (fun _ => 0) = feasible s a := by
  ext l
  simp only [rigid,feasible,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact Finset.card_pos.mp (h.symm ▸ Nat.one_pos)
  rintro ⟨u,hu⟩
  have h := (options_iff _ _ _ _).mp hu
  have uniq := (rigidity_iff h.2).mpr (clean_rigid hc u)
  apply Finset.card_eq_one.mpr
  refine ⟨u,Finset.ext fun v => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro hv
    have h' := (options_iff _ _ _ _).mp hv
    exact uniq v h'.2 (h'.1.trans h.1.symm)
  rintro rfl
  exact hu

include p in
theorem clean_criterion (s : Side 0 m) :
    (∃ x, s.Proper (fun _ => 0) x) ↔ ∃ a, s.Clean a ∧ Odd (feasible s a).card := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (p.response_proper s _).mp h
    obtain ⟨b,hc,he,_⟩ := p.clean_rep s a
    refine ⟨b,hc,?_⟩
    rw [← all_rigid hc,← p.rigid_parity,p.closed,he]
    exact ha
  · rintro ⟨a,hc,h⟩
    rw [← all_rigid hc] at h
    exact (p.closed_criterion s).mpr ⟨a,h⟩

end Palette
end Xinghan.Boundary
