import Marker
import FlatWitness

namespace Xinghan.Blue
open Finset Parity Marker

structure Kite where
  a : ℕ
  b : ℕ
  c : ℕ
  t : ℕ

def base (D : Kite) : Pattern := {D.a,D.b,D.c}

def good (N : ℕ) (D : Kite) : Prop :=
  D.a ≠ D.b ∧ D.a ≠ D.c ∧ D.b ≠ D.c ∧ D.t ∉ base D ∧
  N < (D.a*D.b*D.c)^2 ∧ ∀ q ∈ base D, N < (D.t*q)^2

def cell (D : Kite) : Fin 7 → Pattern :=
  ![base D, {D.t,D.a},{D.t,D.b},{D.t,D.c},
    {D.t,D.a,D.b},{D.t,D.a,D.c},{D.t,D.b,D.c}]

def vote : Fin 7 → ℤ := ![1,1,1,1,-1,-1,-1]

theorem score (N : ℕ) (D : Kite) (hd : good N D) (f : Pattern → ℚ) :
    ∑ i, (vote i : ℚ)*f (cell D i) =
    f (base D) + f {D.t} - f (insert D.t (base D)) + shifted (base D) D.t f := by
  obtain ⟨hab,hac,hbc,_,_,_⟩ := hd
  have h₁ : D.a ∉ ({D.b,D.c} : Pattern) := by simp [hab,hac]
  have h₂ : D.b ∉ ({D.c} : Pattern) := by simp [hbc]
  rw [shifted_apply]
  have hpow : ({D.c} : Pattern).powerset = {∅,{D.c}} := by
    ext X
    simp [subset_singleton_iff]
  simp only [base, sum_powerset_insert h₁, sum_powerset_insert h₂, hpow]
  norm_num [Fin.sum_univ_succ,vote,cell,base,hab,hac,hbc]
  ring

variable {N j : ℕ} {D : Kite}

theorem split_test (hd : good N D) {B : Pattern} (hb : B ∈ cheap N (activeRows N j)) :
    pulse B (insert D.t (base D)) = pulse B (base D) + pulse B {D.t} := by
  have hne := (mem_filter.mp (mem_filter.mp hb).1).2.1
  have hpos (q : ℕ) (hq : q ∈ B) : 1 ≤ q :=
    (univ_mem.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1 hq)).1.pos
  obtain ⟨_,_,_,ht,_,hover⟩ := hd
  by_cases hs : B ⊆ insert D.t (base D)
  · by_cases hm : D.t ∈ B
    · have hno : ¬B ⊆ base D := fun h => ht (h hm)
      have ht' : B ⊆ {D.t} := by
        intro q hq
        by_contra hbad
        have ha := (mem_insert.mp (hs hq)).resolve_left (mt mem_singleton.mpr hbad)
        have hu : ({D.t,q} : Pattern) ⊆ B := by simp [insert_subset_iff,hm,hq]
        have hcost := (subsetCost hu hpos).trans (mem_filter.mp hb).2
        apply (hover q ha).not_ge
        simpa [Ne.symm (mt mem_singleton.mpr hbad)] using hcost
      simp [pulse,hs,hno,ht']
    · have hyes : B ⊆ base D := fun q hq =>
        (mem_insert.mp (hs hq)).resolve_left (fun e => hm (e ▸ hq))
      have hno : ¬B ⊆ {D.t} := by
        obtain ⟨q,hq⟩ := hne
        exact fun h => hm (mem_singleton.mp (h hq) ▸ hq)
      simp [pulse,hs,hyes,hno]
  · have hno : ¬B ⊆ base D := fun h => hs (h.trans (subset_insert _ _))
    have hno' : ¬B ⊆ {D.t} := fun h => hs (h.trans (singleton_subset_iff.mpr (mem_insert_self _ _)))
    simp [pulse,hs,hno,hno']

theorem kills_column (hd : good N D) {B : Pattern} (hb : B ∈ cheap N (activeRows N j)) :
    ∑ i, (if B ⊆ cell D i then vote i else 0) = 0 := by
  have ⟨hab,hac,hbc,ht,hcost,_⟩ := hd
  have hno : B ≠ base D := by
    rintro rfl
    apply hcost.not_ge
    simpa [base,hab,hac,hbc,mul_assoc] using (mem_filter.mp hb).2
  have hno' : B ≠ insert D.t (base D) := by
    intro h
    have hs : base D ⊆ B := by rw [h]; exact subset_insert _ _
    have hc := (subsetCost hs (fun q hq =>
      (univ_mem.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1 hq)).1.pos)).trans
      (mem_filter.mp hb).2
    apply hcost.not_ge
    simpa [base,hab,hac,hbc,mul_assoc] using hc
  have he := score N D hd (pulse B)
  rw [split_test hd hb,atom _ _ _ ht hno',ite_eq_right hno,sub_self,zero_add] at he
  have h : (((∑ i, (if B ⊆ cell D i then vote i else 0)) : ℤ) : ℚ) = 0 := by
    rw [Int.cast_sum,← he]
    refine sum_congr rfl fun i _ => ?_
    simp [pulse]
  exact_mod_cast h


def supplied (N j : ℕ) (n : ℕ) : Prop :=
  ∃ (D : Fin n → Kite) (r : Fin n × Fin 7 → ℕ),
    (∀ i, good N (D i)) ∧ Function.Injective r ∧
      ∀ k, r k ∈ activeRows N j ∧ lab N (r k) = cell (D k.1) k.2

theorem unit_cap {n : ℕ} (h : supplied N j n) (hn : 14 ≤ n) :
    capOK N j 1 := by
  obtain ⟨Z,r,hz,hi,hr⟩ := h
  let I := Fin n × Fin 7
  let S := Finset.univ.image r
  let R := activeRows N j
  let v := fun k : I => vote k.2
  let a := fun p => ∑ k : I, if p = r k then v k else 0
  have hS : S ⊆ R := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact (hr k).1
  have ha (k : I) : a (r k) = v k := by simp [a,hi.eq_iff]
  have zero (p : ℕ) (hp : p ∉ S) : a p = 0 := by
    exact sum_eq_zero fun k hk =>
      ite_eq_right (fun e => hp (mem_image.mpr ⟨k,hk,e.symm⟩))
  have change_rows (f : ℕ → ℤ → ℤ) (hf : ∀ p, f p 0 = 0) :
      (∑ p ∈ R, f p (a p)) = ∑ k : I, f (r k) (v k) := by
    rw [← sum_subset hS (fun p _ hp => (congrArg (f p) (zero p hp)).trans (hf p)),
      show S = univ.image r from rfl, sum_image hi.injOn]
    exact sum_congr rfl fun k _ => by rw [ha]
  have hv (k : I) : |v k| = 1 := by
    change |vote k.2| = 1
    exact (show ∀ z : Fin 7, |vote z| = 1 by decide) _
  have hm : ∑ p ∈ R, a p = (n:ℤ) := by
    rw [change_rows (fun _ x => x) (fun _ => rfl)]
    have h : ∑ i, vote i = 1 := by decide
    simp [I,v,Fintype.sum_prod_type,h]
  have hq : ∑ p ∈ R, (a p)^2 = (n:ℤ)*7 := by
    rw [change_rows (fun _ x => x^2) (fun _ => by simp)]
    have h (k : I) : (v k)^2 = 1 := by rw [← sq_abs,hv]; norm_num
    simp [h,I]
  refine ⟨a,fun p _ => ?_,fun B hb => ?_,?_,?_⟩
  · by_cases hp : p ∈ S
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hp
      simp [ha,hv]
    · simp [zero p hp]
  · rw [sum_filter,change_rows (fun p x => if B ⊆ lab N p then x else 0)
      (fun _ => by simp)]
    rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun i _ => ?_
    simp_rw [fun u => (hr (i,u)).2]
    exact kills_column (hz i) hb
  · rw [hq]
    omega
  · rw [hq,hm]
    have hh : (14:ℤ) ≤ n := by exact_mod_cast hn
    nlinarith


theorem refutation (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      supplied (2*m) j 14) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := g j hj K
  apply (obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr (cap_energy (by omega)
    (unit_cap (hs m hm hk hn h4 hsize hg hf) le_rfl))

end Xinghan.Blue
