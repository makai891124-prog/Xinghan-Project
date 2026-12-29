import SeamRank
import SeamSquare

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! A graph side is a finite set of trivalent vertices and an incidence
bijection. A boundary edge occurs once and an interior edge occurs twice,
with no a priori assumption on connectedness or planar embedding. -/

open Classical

structure Side (n m : ℕ) where
  vertices : ℕ
  incidence : Fin vertices × D ≃ (Fin n ⊕ (Fin m × Bool))

variable {n m k : ℕ} {K : Type} [Field K]

def Side.atSlot (s : Side n m) (x : Word n) (y : Word m)
    (v : Fin s.vertices) (i : D) : D :=
  (Sum.elim x (fun u => y u.1)) (s.incidence (v,i))

def Side.Proper (s : Side n m) (x : Word n) (y : Word m) : Prop :=
  ∀ v, Function.Injective (s.atSlot x y v)

namespace Palette
variable (p : Palette K)

lemma vertex_iff (a : D → D) :
    (∑ i, p.c (a i)) = 0 ↔ Function.Injective a := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,j,hij,hnij⟩ := Function.not_injective_iff.mp hn
    let t := (Finset.univ.erase i).erase j
    have hj : j ∈ (Finset.univ.erase i : Finset D) := Finset.mem_erase.mpr
      ⟨Ne.symm hnij,Finset.mem_univ _⟩
    have ht : t.card = 1 := by
      unfold t
      rw [Finset.card_erase_of_mem hj,
          Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [D]
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _ hj,
      ← add_assoc,hij,p.twice,zero_add,show (Finset.univ.erase i).erase j = _ from hq,
      Finset.sum_singleton] at h
    exact p.nz _ h
  · intro ha
    let e := Equiv.ofBijective a (Finite.injective_iff_bijective.mp ha)
    exact (Equiv.sum_comp e p.c).trans p.sum_c

theorem side_balance (s : Side n m) {x : Word n} {y : Word m} (h : s.Proper x y) :
    p.charge x = 0 := by
  let f := fun q : Fin n ⊕ (Fin m × Bool) => p.c (Sum.elim x (fun u => y u.1) q)
  have he := Equiv.sum_comp s.incidence f
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at he
  have hv (v : Fin s.vertices) : (∑ i : D, f (s.incidence (v,i))) = 0 :=
    (p.vertex_iff _).mpr (h v)
  have hy (i : Fin m) : (∑ b : Bool, f (.inr (i,b))) = 0 := by
    rw [Fintype.sum_bool]
    exact p.twice _
  simp only [hv,hy,Finset.sum_const_zero,add_zero] at he
  exact he.symm

/-- Sum all proper internal assignments. The marking need not be chosen
    with any knowledge of a colouring. -/
def response (s : Side n m) (d : Word m) (x : Word n) : K :=
  ∑ y, if s.Proper x y then p.mark d y else 0

theorem response_exact (s : Side n m) (d : Word m) : p.Exact (p.response s d) := by
  intro x hx
  exact Finset.sum_eq_zero fun y _ => ite_eq_right (fun h => hx (p.side_balance s h))

/-- Both implications hold. Different words on opposite sides cannot be combined. -/
theorem seam_test (hn : 3 ≤ n) (s : Side n m) (t : Side n k) (a : Word m) (b : Word k) :
    (∃ x, p.response s a x ≠ 0 ∧ p.response t b x ≠ 0) ↔
      ∃ d, keep d ∧ cost d ≤ 2*n-3 ∧
        p.moment (fun x => p.response s a x * p.response t b x) d ≠ 0 :=
  p.glue hn _ _ (p.response_exact s a)

lemma response_proper (s : Side n m) (x : Word n) :
    (∃ y, s.Proper x y) ↔ ∃ d, p.response s d x ≠ 0 := by
  let f : Table K m := fun y => if s.Proper x y then 1 else 0
  have hm (d : Word m) : p.moment f d = p.response s d x := by
    simp only [moment,response,f,ite_mul,one_mul,zero_mul]
  constructor
  · rintro ⟨y,hy⟩
    by_contra! hz
    have h := p.all_zero f (fun d => (hm d).trans (hz d)) y
    simp [f,hy] at h
  · rintro ⟨d,hd⟩
    by_contra! h
    exact hd (by simp [response,h])

/-- Design questions with no given colouring. The remaining existential
    statement is exactly an intersection of two extendible-profile sets. -/
theorem all_choices (hn : 3 ≤ n) (s : Side n m) (t : Side n k) :
    (∃ x y z, s.Proper x y ∧ t.Proper x z) ↔
    ∃ a b d, keep d ∧ cost d ≤ 2*n-3 ∧
      p.moment (fun x => p.response s a x * p.response t b x) d ≠ 0 := by
  constructor
  · rintro ⟨x,y,z,hy,hz⟩
    obtain ⟨a,ha⟩ := (p.response_proper s x).mp ⟨y,hy⟩
    obtain ⟨b,hb⟩ := (p.response_proper t x).mp ⟨z,hz⟩
    exact ⟨a,b,(p.seam_test hn s t a b).mp ⟨x,ha,hb⟩⟩
  · rintro ⟨a,b,hd⟩
    obtain ⟨x,ha,hb⟩ := (p.seam_test hn s t a b).mpr hd
    obtain ⟨y,hy⟩ := (p.response_proper s x).mpr ⟨a,ha⟩
    obtain ⟨z,hz⟩ := (p.response_proper t x).mpr ⟨b,hb⟩
    exact ⟨x,y,z,hy,hz⟩

end Palette
end Xinghan.Boundary
