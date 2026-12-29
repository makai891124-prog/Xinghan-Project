import SeamOperators
import SeamSupports

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
variable {m k : ℕ}
open Classical

/-- All local readings and all port shifts on one fixed side. -/
def orbit (s : Side n m) : Submodule K (Table K n) :=
  Submodule.span K (Set.range (fun q : Word m × Word n =>
    (fun y => p.mark q.2 y * p.response s q.1 y : Table K n)))

lemma projected_response (s : Side n m) (a : Word m) (x : Word n) :
    p.projector x (p.response s a) ∈ p.orbit s := by
  rw [p.spectral]
  apply Submodule.sum_mem
  intro d _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(a,d),rfl⟩

theorem orbit_space (s : Side n m) :
    p.orbit s = supported K s.extendsWord := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨⟨a,d⟩,rfl⟩
    apply supported_mem.mpr
    intro y hy
    have hz : p.response s a y = 0 := by
      by_contra h
      exact hy ((p.response_proper s y).mpr ⟨a,h⟩)
    simp [hz]
  · apply supported_le
    intro x hx
    obtain ⟨a,ha⟩ := (p.response_proper s x).mp hx
    have h := (p.orbit s).smul_mem (p.response s a x)⁻¹ (p.projected_response s a x)
    convert h using 1
    funext y
    rw [Pi.smul_apply,smul_eq_mul,p.projector_value,atom]
    split <;> simp [ha]

theorem orbit_rank (s : Side n m) :
    Module.finrank K (p.orbit s) = Fintype.card {x // s.extendsWord x} := by
  rw [p.orbit_space,supported_rank]

theorem joint_rank (s : Side n m) (t : Side n k) :
    Module.finrank K ↥(p.orbit s ⊓ p.orbit t) = Fintype.card (s.intersect t) := by
  rw [p.orbit_space,p.orbit_space,supported_inf,supported_rank]

theorem joint_budget (s : Side n m) (t : Side n k) :
    Module.finrank K (p.orbit s) + Module.finrank K (p.orbit t) ≤
      size n + Fintype.card (s.intersect t) := by
  have hs (l : ℕ) (u : Side n l) : p.orbit u ≤ supported K (fun x => p.charge x = 0) := by
    rw [p.orbit_space]
    intro f h
    exact supported_mem.mpr fun x hx => supported_mem.mp h x
      fun ⟨_,hy⟩ => hx (p.side_balance u hy)
  have hl := Submodule.finrank_mono (sup_le (hs _ s) (hs _ t))
  rw [supported_rank,p.valid_size] at hl
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,p.joint_rank]
  exact Nat.add_le_add_right hl _

theorem rank_forces_reading (hn : 3 ≤ n) (s : Side n m) (t : Side n k)
    (h : size n < Module.finrank K (p.orbit s) + Module.finrank K (p.orbit t)) :
    ∃ a b d, keep d ∧ cost d ≤ 2*n-3 ∧
      p.moment (fun x => p.response s a x * p.response t b x) d ≠ 0 := by
  have hpos : 0 < Fintype.card (s.intersect t) := by have := p.joint_budget s t; omega
  obtain ⟨⟨x,⟨y,hy⟩,⟨z,hz⟩⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact (p.all_choices hn s t).mp ⟨x,y,z,hy,hz⟩

end Palette
end Xinghan.Boundary
