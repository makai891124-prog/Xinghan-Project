import MixRepeated

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


structure Bank (G : Hypermap D) (U : Set (Site G)) (p : I → D) : Prop where
  inj : Injective p
  leaves : ∀ i, exiting G U (p i)
  all : ∀ x, exiting G U x → ∃ i, p i = x

lemma Bank.reverse (r : Bank G U p) (h : G.Plain) :
    Bank G Uᶜ (G.edge ∘ p) := by
  refine ⟨G.edgeI.comp r.inj,?_,?_⟩
  · intro i
    exact ⟨(r.leaves i).2,fun d => d (by simp only [comp_apply,G.plain_eq h];exact (r.leaves i).1)⟩
  intro x t
  have j : site G (G.edge x) ∈ U := not_not.mp t.2
  obtain ⟨i,e⟩ := r.all (G.edge x) ⟨j,by rw [G.plain_eq h];exact t.1⟩
  exact ⟨i,by rw [comp_apply,e,G.plain_eq h]⟩

variable [Fintype I]

lemma Bank.reindex (r : Bank G U p) {A : Type} [AddCommMonoid A] (f : D → A) :
    (∑ i, f (p i)) = ∑ x, if exiting G U x then f x else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i _ => p i)
  · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.leaves i⟩
  · exact fun _ _ _ _ e => r.inj e
  · intro x d
    obtain ⟨i,g⟩ := r.all x (Finset.mem_filter.mp d).2
    exact ⟨i,Finset.mem_univ _,g⟩
  exact fun _ _ => rfl

lemma Bank.tally (r : Bank G U p) (h : G.PlainCubic) (u : D → ℚ) :
    cut (net h) u U = ∑ i, u (p i) := by
  rw [r.reindex]
  apply Finset.sum_congr rfl
  intro x _
  by_cases k : exiting G U x
  · rw [ite_eq_left (show (net h).out U x from k),ite_eq_left k]
  rw [ite_eq_right (show ¬ (net h).out U x from k),ite_eq_right k]

lemma Bank.count (r : Bank G U p) : borderSize G U = Fintype.card I := by
  have z := r.reindex (fun _ => (1:ℕ))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at z
  exact z.symm

theorem bank_five (k : borderSize G U = 5) : ∃ p : Fin 5 → D, Bank G U p := by
  let T := Finset.univ.filter (fun x => exiting G U x)
  have j : Fintype.card T = 5 := by
    rw [borderSize,Finset.sum_boole,Nat.cast_id] at k
    rw [Fintype.card_coe]
    exact k
  let e := (Fintype.equivFinOfCardEq j).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => (Finset.mem_filter.mp (e i).property).2,?_⟩
  intro x l
  obtain ⟨i,g⟩ := e.surjective ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩⟩
  exact ⟨i,congrArg Subtype.val g⟩

end Marginal

end Xinghan.Plane
