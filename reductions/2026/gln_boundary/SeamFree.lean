import SeamCut
import SeamRigid

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! Free reversals on the very same labelled vertices. Only an undotted
edge with two nonflat ends can carry a reversal from one end to the other. -/
open Classical

variable {n m : ℕ}

def toggle (s : Side n m) (u : State s) (U : Finset (Fin s.vertices)) : State s :=
  fun v => if v ∈ U then reflect (u v) else u v

lemma layout_toggle (s : Side n m) (u : State s) (U : Finset (Fin s.vertices)) :
    layout s (toggle s u U) = layout s u := by
  funext v
  simp only [layout,toggle]
  split <;> rfl

lemma toggle_slot (s : Side n m) (u : State s) (U : Finset (Fin s.vertices)) (i) :
    (s.readHeight (toggle s u U) i).val =
      if s.owner i ∈ U then 2 - (s.readHeight u i).val else (s.readHeight u i).val := by
  by_cases hh : s.owner i ∈ U
  · rw [ite_eq_left hh]
    unfold Side.owner at hh
    simp only [Side.readHeight,toggle,ite_eq_left hh,heights_reflect,Fin.val_rev]
    omega
  · rw [ite_eq_right hh]
    unfold Side.owner at hh
    simp only [Side.readHeight,toggle,ite_eq_right hh]

lemma toggle_diff {s : Side n m} {u : State s} {U : Finset (Fin s.vertices)}
    (h : U.Nonempty) : toggle s u U ≠ u := by
  obtain ⟨v,hv⟩ := h
  intro e
  have he := congrArg Prod.snd (congrFun e v)
  simp [toggle,hv,reflect] at he

lemma toggle_rep {s : Side n m} {u v : State s} (h : layout s v = layout s u) :
    ∃ U, toggle s u U = v := by
  refine ⟨Finset.univ.filter (fun i => v i ≠ u i), ?_⟩
  funext i
  by_cases e : v i = u i
  · simp [toggle,e]
  have he := (phase_options (show (v i).1 = (u i).1 from congrFun h i)).resolve_left e
  simp only [toggle,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_left e]
  exact he.symm

namespace Palette

def Free (s : Side n m) (a : Word m) (u : State s) (U : Finset (Fin s.vertices)) : Prop :=
  (∀ i, s.owner (.inl i) ∈ U → (s.rim u i).val = 1) ∧
    ∀ e, (s.touches U e true ∧ s.touches U e false ∧ a e = 0) ∨
      ∀ b, s.touches U e b → (s.ends u b e).val = 1

lemma toggle_rule {s : Side n m} {a : Word m} {d : Word n} {u : State s}
    (h : Compatible s a d u) (U : Finset (Fin s.vertices)) :
    Compatible s a d (toggle s u U) ↔ Free s a u U := by
  constructor
  · intro he
    constructor
    · intro i hi
      have ht := he.1 i
      have hu := h.1 i
      unfold Side.rim at *
      rw [toggle_slot,ite_eq_left hi] at ht
      omega
    intro e
    have hs := layout_toggle s u U
    have ht := both_ends (a := a e)
      (x := s.ends (toggle s u U) true e) (y := s.ends (toggle s u U) false e)
      (u := s.ends u true e) (v := s.ends u false e) (he.2 e) (h.2 e)
      (slot_flat hs _) (slot_flat hs _)
    rcases ht with ⟨ht,hf⟩|⟨ha,ht,hf⟩
    · right
      intro b hb
      have eq : (s.ends (toggle s u U) b e).val = (s.ends u b e).val := by
        cases b <;> simp [ht,hf]
      unfold Side.ends at eq ⊢
      unfold Side.touches at hb
      rw [toggle_slot,ite_eq_left hb] at eq
      omega
    · have touched (b : Bool) (hn : s.ends (toggle s u U) b e ≠ s.ends u b e) :
          s.touches U e b := by
        by_contra hh
        apply hn
        apply Fin.ext
        unfold Side.touches at hh
        unfold Side.ends
        rw [toggle_slot,ite_eq_right hh]
      exact Or.inl ⟨touched true ht,touched false hf,ha⟩
  · intro he
    constructor
    · intro i
      have hi := h.1 i
      unfold Side.rim at *
      rw [toggle_slot]
      split
      next hm =>
        have hz := he.1 i hm
        unfold Side.rim at hz
        omega
      next => exact hi
    intro e
    have hi := h.2 e
    rcases he.2 e with ⟨ht,hf,ha⟩|hh
    · unfold Side.ends at *
      unfold Side.touches at ht hf
      rw [toggle_slot,toggle_slot,ite_eq_left ht,ite_eq_left hf,ha,Fin.val_zero]
      rw [ha,Fin.val_zero] at hi
      have := (s.readHeight u (.inr (e,true))).isLt
      have := (s.readHeight u (.inr (e,false))).isLt
      omega
    · have fix (b : Bool) : (s.ends (toggle s u U) b e).val = (s.ends u b e).val := by
        unfold Side.ends
        rw [toggle_slot]
        split
        next hb =>
          have hz := hh b hb
          unfold Side.ends at hz
          omega
        next => rfl
      rw [fix,fix]
      exact hi

theorem rigidity_iff {s : Side n m} {a : Word m} {d : Word n} {u : State s}
    (h : Compatible s a d u) :
    (∀ v, Compatible s a d v → layout s v = layout s u → v = u) ↔
    ∀ U : Finset (Fin s.vertices), U.Nonempty → ¬Free s a u U := by
  constructor
  · intro hv U hu he
    exact toggle_diff hu (hv _ ((toggle_rule h U).mpr he) (layout_toggle s u U))
  · intro hu v hv he
    obtain ⟨U,rfl⟩ := toggle_rep he
    rcases U.eq_empty_or_nonempty with hz|hn
    · subst U; funext i; simp [toggle]
    exact (hu U hn ((toggle_rule h U).mp hv)).elim

variable {K : Type} [Field K] (p : Palette K)

theorem joint_witness (s : Side n m) (a : Word m) (d : Word n) (h : p.readSide s a d ≠ 0) :
    ∃ u, Compatible s a d u ∧ cost d + cost a = n + 3*(high s a u).card ∧
      (∀ U : Finset (Fin s.vertices), U.Nonempty → ¬Free s a u U) ∧
      ∀ U, volume s a d u U + ∑ e, flux s u U e = 0 ∧
        |volume s a d u U| ≤ ((boundary s U).card : ℤ) := by
  obtain ⟨t,ht,hu,hb⟩ := p.one_layout s a d h
  exact ⟨t,ht,hb,(rigidity_iff ht).mp hu,fun U => ⟨conservation ht U,cut_bound ht U⟩⟩

theorem closed (s : Side 0 m) (a : Word m) :
    p.readSide s a (fun _ => 0) = p.response s a (fun _ => 0) := by
  rw [readSide,moment,Fintype.sum_unique]
  simp only [mark,twist,Finset.univ_eq_empty,Finset.prod_empty,one_pow,mul_one]
  exact congrArg _ (Subsingleton.elim _ _)

include p in
theorem closed_criterion (s : Side 0 m) :
    (∃ y, s.Proper (fun _ => 0) y) ↔ ∃ a, Odd (rigid s a (fun _ => 0)).card := by
  rw [p.response_proper]
  exact exists_congr fun a => by rw [← p.closed, p.rigid_parity]

end Palette
end Xinghan.Boundary
