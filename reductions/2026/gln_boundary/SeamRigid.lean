import SeamOrientation

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
variable {m : ℕ}

open Classical

def options (s : Side n m) (a : Word m) (d : Word n) (l : Layout s) : Finset (State s) :=
  Finset.univ.filter fun u => layout s u = l ∧ Compatible s a d u

lemma options_iff {s : Side n m} (a : Word m) (d : Word n) (l : Layout s) (u : State s) :
    u ∈ options s a d l ↔ layout s u = l ∧ Compatible s a d u := by
  simp [options]

def rigid (s : Side n m) (a : Word m) (d : Word n) :=
  Finset.univ.filter fun l : Layout s => (options s a d l).card = 1

include p in
lemma drop_fibre (s : Side n m) (a : Word m) (d : Word n) (l : Layout s) :
    (∑ _ ∈ options s a d l, (1 : K)) = if (options s a d l).card = 1 then 1 else 0 := by
  by_cases eq : (options s a d l).card = 1
  · simp [eq]
  rw [ite_eq_right eq]
  rcases (options s a d l).eq_empty_or_nonempty with h | ⟨u,hu⟩
  · simp [h]
  obtain ⟨v,hv,hne⟩ : ∃ v ∈ options s a d l, u ≠ v := by
    by_contra! h
    exact eq (Finset.card_eq_one.mpr ⟨u,Finset.ext fun v =>
      ⟨fun hv => Finset.mem_singleton.mpr (h v hv).symm,
        fun hv => (Finset.mem_singleton.mp hv).symm ▸ hu⟩⟩)
  rw [options_iff] at hu hv
  have hl := hu.1.trans hv.1.symm
  apply Finset.sum_involution (fun w _ => exchange s u v w)
  · exact fun _ _ => p.twice 1
  · exact fun w _ _ => exchange_ne hl hne w
  · intro w hw
    rw [options_iff] at hw ⊢
    exact ⟨(layout_exchange _ _ _).trans hw.1, exchange_ok hu.2 hv.2 hw.2 hl
      (hu.1.trans hw.1.symm)⟩
  · exact fun w _ => exchange_twice _ _ w

lemma group_layouts (s : Side n m) (a : Word m) (d : Word n) :
    p.readSide s a d = ∑ l : Layout s, ∑ _ ∈ options s a d l, (1 : K) := by
  rw [p.parity_sum]
  simp only [options, Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.univ (α := Layout s)) (t := Finset.univ (α := State s))]
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases h : Compatible s a d u
  · simp [h]
  · simp [h]

theorem rigid_count (s : Side n m) (a : Word m) (d : Word n) :
    p.readSide s a d = ((rigid s a d).card : K) := by
  rw [p.group_layouts]
  simp only [p.drop_fibre,rigid,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

include p in
lemma natBit (k : ℕ) : (k : K) = if Odd k then 1 else 0 := by
  rcases Nat.even_or_odd k with h|h
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr h)]
    obtain ⟨u,rfl⟩ := h
    rw [Nat.cast_add,p.twice]
  · rw [ite_eq_left h]
    obtain ⟨u,rfl⟩ := h
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,p.two,zero_mul,Nat.cast_one,zero_add]

/-- Every surviving layout has a
unique completion on the original set of vertices. -/
theorem rigid_parity (s : Side n m) (a : Word m) (d : Word n) :
    p.readSide s a d ≠ 0 ↔ Odd (rigid s a d).card := by
  rw [p.rigid_count,p.natBit]
  simp

theorem one_layout (s : Side n m) (a : Word m) (d : Word n) (h : p.readSide s a d ≠ 0) :
    ∃ u, Compatible s a d u ∧
      (∀ v, Compatible s a d v → layout s v = layout s u → v = u) ∧
      cost d + cost a = n + 3*(high s a u).card := by
  obtain ⟨l,hl⟩ := Finset.card_pos.mp ((p.rigid_parity s a d).mp h).pos
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hl).2
  have ho := (options_iff a d l u).mp (by rw [hu]; simp)
  refine ⟨u,ho.2,?_,global_budget ho.2⟩
  intro v hv he
  have hh := (options_iff a d l v).mpr ⟨he.trans ho.1,hv⟩
  rwa [hu,Finset.mem_singleton] at hh

end Palette
end Xinghan.Boundary
